The garbage collector of compiled programs
==========================================

This document describes the garbage collector (GC) of the programs produced by
`pml -c`.

Goals:

- allocation is only an addition and a comparison;
- few objects are promoted to the major heap, and each of them is copied once;
- a program without mutable data does not pay for a write barrier;
- several threads can run in parallel, and none of them has to stop the others.

**Values are immutable** in PML, except lazy values and arrays. A block only points to
blocks that are older than itself, and two copies of an immutable block can be used one
for the other. The GC relies on this.


Blocks
------

A value is a word: an odd integer (constructor without argument), or a pointer
to a block. A word `W` is stored just before each block:

    W        header, or new address of the block when it has been moved
    ------
    fields

From the lowest bit, the header contains:

    8 bits   always 1, mark for the minor GC, colour for the major one, kind, 2 free bits
    10 bits  number of values
    6 bits   number of other words, for instance machine integers
    8 bits   mask: which ones of the first other words are values
    32 bits  for the program: index of the constructor, if it is needed, and small fields

The values come first, and then the other words. The mask is for the fields of polymorphic
blocks that contain a value or a raw integer: their position does not depend on it. The small
fields are the integers and the constructors without argument that need few bits. The GC
only copies them, so they may be anywhere in the last 32 bits: see `Repr.small_fields`.

A polymorphic field that may be a small integer is *packed*: 4 bits of the header give its
representation. The field follows them if it is small enough, otherwise it is in a word
after the values, and the mask is set as before. So the size of the block depends on the
field: see `Repr.packed_fields`. The other *kinds* are the closures and the
lazy values, that start with the address of their code, the static blocks, which are not
visited, and the continuations, with a size of 56 bits. So the GC does not need to know
the types: the blocks of a polymorphic function like `fold_left` describe themselves.

The *arrays* have their own kind and another header:

    8 bits   as above
    1 bit    are the elements values, that the GC must visit?
    1 bit    is there a word with the first index? Otherwise it is 0
    2 bits   free
    4 bits   representation of the elements: values, type of the integers, or both
    4 bits   type of the indexes, for the programs that use several ones
    44 bits  number of words

The block contains the number of elements, possibly the first index, and the elements.
Integers have their own size, and constructors without argument use 1, 2, 4 or 8 bits when
the type of the elements is known at this place (see `Repr.array`). Otherwise the program
reads the representation in the header. An array where integers and other values are mixed
has its integers in blocks: the array is converted when the first different element comes.

Since the new address is written in `W`, and not in the fields, **the old copy of a block
can still be read** by a program that has not seen the new address. But a program that reads the
header must test its lowest bit, and read the one of the new block if it is 0. This is also needed
with one thread: a block of the active heap does not move when the stack is visited, but the same
collection copies it if it then finds it in a block of the major heap. The stack keeps the old
address until the next collection. For the same reason, the state of a lazy value is always read
and written in its last copy.


The stack
---------

The GC moves blocks, so it must find, and update, all the values which are used by the
functions being executed. They are in the native stack, where LLVM wants to put them.

**Constants.** The compiler writes some values in the executable (see `constants.ml`). They are
static blocks: they are never moved or marked, and they only point to other ones. The program
never updates them in place.

**Two registers.** These tables cannot say that a register is a value or a raw integer
according to the call. So a variable that may be both has two registers: a value, and a raw
integer. When it is an integer, the first one contains the odd number `CRaw` (-13), that the
GC does not visit. This is only used where both kinds may come (see `repr.ml`).

**Tables.** A value is a pointer in the address space 1, and the calls that may start a
GC are *statepoints*. For each of them, LLVM saves the living values in the frame, reads
them after the call, and gives a table with the return address, the size of the frame and
the positions of these values. The runtime makes a hash table of it, with a mask for each
64 words of the frame. To visit the stack, the GC starts from the return address of the
function that called it. The table gives the values to update, and the size gives the
next frame, with its return address. The program writes nothing for the GC.

**Frames.** Only functions compiled by LLVM can call other ones, so there is no frame of
a C function in the middle of the stack. `delim`, `save` and the forcing of a task are
written in LLVM, and call C functions that return immediately.

**Calls.** The allocation pointer is the first argument of the functions, and their first
result, so it is always in a register. All the functions that may allocate have the same
type, with six parameters in registers, and undefined values for the ones which are not
used. So LLVM can guarantee that the tail calls are jumps (`musttail`). After the fifth
value, the arguments are written in an array, that the called function reads before
anything else.

**Age of the frames.** The frames contain no age, but the GC must know which ones did
not run since the last collections. It replaces the return address to the first frame that
it does not have to visit again by the address of a small function. As long as the
program does not return there, nothing has changed below. When it does, this function
puts the limit further in the stack, always twice as far, and jumps to the real address.
A second limit, below this one, is the first frame that has been visited by two
collections. So a call costs nothing. A tail call may move the return address: the GC
finds it again when it visits the stack.

This is not possible if the processor checks the return addresses (*shadow stack* of
some x86 processors), which must not be enabled for these programs.

**Addresses inside the blocks.** The tables only contain the addresses of the blocks. LLVM
may want to keep the address of a field during a call, when it is used before and after. So
these addresses are computed again just before each use, after the optimisations and before
the statepoints are added (see `sink_addresses` in `link.ml`).

**What LLVM may do.** Before the statepoints are added, LLVM does not know that a call
moves the blocks. It must never move an address after a call in another form than a value
of the address space 1: an integer, a C pointer, or a field of a structure. The
conversions use an empty assembly instruction which cannot be moved. The structures, which
are the results of functions, are replaced by their fields after the optimisations (see
`remove_structures`). LLVM also knows that the headers and the bounds of the arrays are
never in the same place as the elements.


Continuations
-------------

`save` copies the stack down to the enclosing `delim`. `restore` writes it back at the
same address.

The copy is visited like the stack itself: a constant is added to all the addresses. It
contains the real return address. `restore` forgets the limits, so the next collection
visits all the frames.

**Without a copy.** Most of the continuations only leave a computation, as the errors of `lib/error.pml`. If the
continuation, and the functions that contain it, are not used after the end of `save` (`here` in
`track.ml`), the frames below are still in the stack when `restore` is called. Then the function `pml_save_here`
keeps its own frame during the whole computation, and only the small frame of the C function which
calls `setjmp` is copied. The time does not depend on the size of the stack. If another continuation is saved
inside, and used after the end of this `save`, it puts back the whole stack, with this frame: so both
kinds can be mixed. Nothing is executed twice, so these continuations do not prevent the updates.

A copy is an ordinary block: it is allocated in the active heap, visited only if the
program can still use it, and promoted like the others.


Minor heaps
-----------

There are two minor heaps:

- the **active** heap, where the program allocates;
- the **static** heap, which was active before the last collection.

A minor collection starts when the active heap is full. It promotes the living
blocks of the static heap, which is then empty. The blocks of the active heap do
not move:

1. The roots are visited: the stack, the structures of the files and the grey
   values.
2. To visit a value:
   - it is atomic or in the major heap: nothing to do;
   - it is in the active heap: if it is not marked, mark it and visit its fields;
   - it is in the static heap: if `W` is an address, the value is replaced by this
     address. Otherwise the block is copied in the major heap, the address of the
     copy is written in `W`, and the fields of the copy are visited.
3. The active heap becomes the static heap. The static heap becomes the active
   heap, and it is empty.

Blocks to visit are kept in a list and not in the stack.

A block is promoted when it is still alive at the end of the second collection
that sees it: it has lived for at least the time needed to fill a heap. It is
visited twice and copied once. In OCaml, a block allocated just before a minor
collection is promoted, even if it is dead a moment later.

The blocks of the active heap have to be visited, even if they do not move, to
find and update their pointers to the static heap. Dead blocks cost nothing.

**The static heap is visited**, and not considered as a set of roots. Otherwise, a
dead block of this heap would keep what it points to alive. This matters for lazy
values: a stream which is read once is a chain of lazy values, each of them pointing
to a more recent one. If one dead cell is a root (because it is in the major heap, or
in a heap which is not visited), all the next cells are kept alive.

**When many blocks survive**, the static heap is not useful: they are visited twice, and
promoted anyway. If the living blocks of the active heap are more than a quarter of what has
been allocated, the next collection promotes them at once, and there is no static heap after
it. This is not done if more than half of the blocks kept by the previous collection were dead
at the next one. A phase that builds a big structure is then faster, and the other ones still
use two heaps.

With `PML_GC=heaps=1`, there is a single minor heap, whose living blocks are promoted
immediately, to compare (see `bench/gc.sh`).
The mark bits are not cleared. A block is marked when it is in the active heap,
and the bit is not used any more when this heap becomes static.


### Allocation

An allocation increments a pointer, and compares it to the end of the active heap. This
pointer is always in a register (see above). Otherwise each allocation would wait for the
previous one to be written in memory. It is copied in the state of the thread when a GC
starts or when the thread stops, and read again after.


### Size of the minor heaps

Each thread chooses the size of its own heaps. The cost of a minor collection is the
number of visited words divided by the number of words allocated since the previous
one. After each collection, the size decreases if the cost is below a threshold, and is
doubled otherwise.

A program that needs all its blocks gains nothing with a bigger heap, but does not lose
either: a survivor is visited and copied once, whatever the size. Keeping a small heap in this
case, because no other size seems better, is a trap: the next phase of the program may need a
big one, and the sizes just above are not enough to see it (`bench/binary_trees.pml`).

The greatest size is 8 megabytes, also with several threads, even if all their minor heaps do not
fit in the last cache: smaller heaps cost more collections and copies. With 8 threads and a cache of 24 megabytes, `bench/par_sort.pml` needs 1.13 s, and
1.97 s with 1.5 megabytes for each heap.

An array of more than 32 kilobytes is allocated in the major heap: it is never copied, and
does not change the size of the minor heaps.

The options `size`, `min` and `max` give the initial size and the limits in
kilobytes, `threshold` is the threshold in thousandths, and `dynamic=0` keeps the
initial size.


Grey values
-----------

A *grey value* is a field of a block in the major heap which contains a pointer
to a minor heap. The minor collections must visit them, and they are kept in a
list. Without mutation, there would be none: a block is older than the blocks
that point to it, so when a block is promoted, its fields are already in the
major heap or are promoted by the same collection.

They have two origins:

- a write in a block of the major heap (see below);
- the GC itself: when it promotes a mutable block of the static heap that points
  to the active heap, it adds the field to the list.

After a collection, a field remains in the list only if it still points to the
heap that is now static. The next collection will promote this value, so a grey
value stays at most two collections in the list, unless it is modified again.


Mutable data
------------

**Lazy values** are written once, when they are computed. Reading a lazy value
that is already computed costs nothing more. The values used by the computation are
forgotten when it starts: the size in `W` is changed to keep only the result.

**Arrays** are the only other mutable data.

The write barrier is only executed when a pointer is written in one of these
blocks:

    F(b)[i] = v;
    if (is_major(b) && is_minor(v)) add_grey(&F(b)[i]);

Nothing is needed when `b` is in the static heap: the GC finds the pointer when
it promotes `b`.

There is nothing to do either for a pointer from the static heap to the active heap
of the same thread: if the block is alive, it is promoted by the next collection,
which then finds the pointer.

While the major GC is marking, the old value is given to it (see below).


Major heap
----------

A mark and sweep collector, which does not move blocks. The blocks are in pages, and a
page contains blocks of a single size. Big blocks are allocated alone. This heap is not
compacted.

**The major GC runs in its own thread**, at the same time as the program. A cycle has
three phases:

1. *Snapshot.* All the threads are stopped, and their minor heaps are collected. This
   finds all the pointers from the stacks and the minor heaps to the major heap: these
   blocks are marked. The frames of the stacks are all visited, even the old
   ones. This is the only pause, a little longer than a minor collection.
2. *Mark.* The GC visits everything that can be reached from the marked blocks. The
   program runs.
3. *Sweep.* The dead blocks of each page are added to the lists of free blocks. The
   program runs, and can allocate in these pages.

**Everything that can be reached at the time of the snapshot is kept.** The program can
only use these blocks, or blocks promoted later. The blocks are immutable, except the
lazy values, so there is little to do for this to be true:

- a block promoted during a cycle is already marked. What it contains could be reached
  at the time of the snapshot, or has been promoted later;
- when a lazy value of the major heap forgets the values used by its computation, or if
  its result is replaced by another one, the *old* values are given to the GC first.

Nothing is needed when a value is read or when a result is written for the first time.
The phase ends when there is nothing left to visit, and no value given by the program.

**Colors.** The mark is one bit of `W`. Its meaning changes at each cycle, so that the
marks do not have to be cleared: when a cycle starts, all the blocks become unmarked.
Only the thread of the GC gives a mark to an existing block. The first word of a free
block is even, so the sweep recognises the blocks which are already in a list, even if
a thread is allocating them.

**Allocation.** Each thread has its own list of free blocks for each size. It takes the
lock of the major heap only to get another list or another page.

**Speed.** A cycle starts when the heap has grown by half. If the program allocates
faster than the GC, the heap grows. Above a second limit, a thread that starts a minor
collection waits for the end of the cycle.

With `PML_GC=sync`, the whole cycle is done during the pause, to compare.


Several threads
---------------

All the state of the GC is in a structure, and never in global variables. There is
one structure for each thread, with its minor heaps. The major heap is shared.

**Each thread collects its own minor heaps**, while the others run or do the same.

**A thread can use young values of another one.** They are not copied when they are
shared. Two copies of an immutable block are equivalent, so a thread `B` can read a
block of `A` even after `A` has promoted it. The old memory only has to be kept as long
as somebody may read it:

- After a collection of `A`, its static heap is *retired*, and `A` uses another heap.
  Nobody waits.
- `B` can only find a first pointer to a minor heap of `A` by reading the result of a
  lazy value, or by stealing a task. Reading the fields of immutable blocks needs no
  test.
- When a collection of `B` visits a block of `A`, it promotes it, with all that it
  contains. The copy is made first, then its address is written in `W` with an atomic
  compare-and-swap, and the first thread wins. After its collection, `B` does not use
  any block of another thread.

Nothing has to be done for `A` when `B` promotes one of its blocks: the old block can
still be read, and the next collection of `A` finds the new address in `W`.

**Horizons.** The retired heaps are numbered. Each thread, and each heap, has a
*horizon* `h`: it may only contain pointers to heaps retired after `h`, or not retired.

- After its collection, a thread has no horizon, because it only uses its own heaps.
- When it reads a first pointer to a heap, its horizon becomes at most the one of this
  heap, and at most the current number.
- A heap keeps the horizon that its thread had when it was active.
- A retired heap is used again when its number is less than all the horizons: those of
  the threads, and those of the heaps that are kept.

So a thread that shares nothing never prevents the others from using their heaps
again. If a thread has more than two retired heaps, it asks the threads with a horizon
to do a collection. If one of them sleeps, the collection is done for it.
A thread also counts as stopped during a function of C that may wait: one with the sign `ꜝ` and no array.

To read the result of a lazy value which is in another minor heap, `B` reads it, changes
its horizon, and reads it again. If it has not changed, the heap was not free, because
its owner updates this result before its heap is retired.

**Private collections.** If no thread has a horizon when a collection starts, no other
thread has a pointer to the heaps that are collected. This is the usual case when the
tasks are long. The collection is then *private*: a thread that wants a first pointer to
these heaps waits for its end. So the blocks are visited without atomic operations, and
there is no copy in progress to wait for.

**Copies in progress.** The address of a copy is visible before what the copy contains
is updated. This may take the work of several threads: a finished copy may contain the
address of another one, that another thread has just started. Until then, a copy contains
addresses of minor heaps that are used now. So nobody waits: a thread that may have seen such a
copy has an horizon, as if it had seen these heaps, and they are kept until its next collection.

- At the end of its own copies, a thread has no horizon if no thread copies: then all the copies are
  finished. It has none either if it can not have seen a copy of another one: it had no horizon,
  and it did not find that another thread has copied one of its blocks. A flag in `W`, next to the address of
  the copy, says it. So the threads whose tasks are long never depend on each other.
- When it gives a value of the major heap to the other threads, the flag `doubt` says that it may
  contain unfinished copies. The thread that reads the value then has an horizon too. The next collection of
  all the threads resets the flag.
- Only a global variable has to wait, because it is read without any test.

A private collection has nothing to do with these copies.

**Written fields.** A list which is built from its beginning has a hole in its last block. If a collection moves this
block to the major heap, the next one is written in it, so a block of the major heap points to a minor heap. This field
is in a list, for the next collection. Nobody else can reach this block yet. So before a thread gives a value to the other
ones (the result of a lazy value, a new task), `publish` promotes what these fields contain.

**Updates.** `update r t` writes the record `t` in the block of `r`. The compiler checks
that the old fields are not read any more, and that only one thread can reach the block.
The block may have been copied with an older one that contains it, even during a collection
that has already visited the address that the program uses. So the program always writes in
the last copy. It does not look for it if the block has just been created or written, and
nothing may have moved it since: a loop that does not allocate only does it once, before
the first step (see `add_last` in `code.ml`). If the block is in the major heap, and the new field in a minor heap:

- with one thread, the block and the position are added to the list `fields`, which is
  visited by the next collection. If the old field was also in a minor heap, they are
  already in the list;
- with several threads, the new field is promoted, as the results of the tasks.

A field that already contains the new value is not written: when a function rebuilds a path of a
tree, most of the children are the same.

`update young r t` only writes in `r` if it is in a minor heap. Otherwise a new block is
allocated: it will be promoted next to the blocks around it, whereas an old list which is
updated remains scattered in the memory. The conditions and the result are the same.

**Calls under a constructor.** In `x :: f y`, the block is allocated before the call, and `f`
writes its result in it, so this call is a jump (see `modcons.ml`). Only this thread knows the
block before the end, and the GC sees the unit value in the missing field. The next block is
usually written in it before any collection. Otherwise, this is an update as above. If `f` may
capture its continuation, the block could be filled several times: this is not done when the
type of `f` allows it.

`update t (array_set t i x)` works like the update of a record: all the elements are considered as one
field, and the bounds do not change. If the representation of the array does not accept the
new element, the result is a new array.

**Parts of an array.** A part given by `part_left` or `part_right` is the same block as the
whole array: nothing is allocated, and the bounds of the part are only known by the proofs.
If a program cuts arrays and writes in their parts, these arrays are always in the major heap,
so they do not move, and two threads can write in two parts. The cuts are between two bytes,
which is proved (`aligned` in `lib/array_part.pml`), because small elements may use less than
8 bits. All the elements have the same representation. `part_join` only copies the elements if
the two parts are not in the same block. The analysis of the updates considers the two parts
for the same cut as two different fields.

**Updates in a task.** `parallel t` can write in the block of a variable of `t`, if the rest of
the program does not use the variable after the creation of the task. The task may copy the
block at any time, so the other threads do not write in it either. A thread that writes in a
block which is in the minor heap of another one promotes it first, because the GC of this other
thread may copy it at the same time. The result may also be
updated, if the task is only forced once.

**Lazy values** are the only blocks that change while several threads can reach them. A
block and its copy must have the same result, even if a thread writes while another one
copies:

- the thread that writes does it in the block, and then reads `W`. If there is a copy, it
  writes in the copy too;
- the thread that copies writes the address in `W`, and then reads the state of the block
  again. If it has changed, it changes the copy.

At least one of them sees what the other has done. The same is true for the states of
the tasks.

A result may stay in a minor heap if it belongs to the thread that writes it, and if the
lazy value is in its own heap or in the major heap (it is then a grey value). Otherwise,
the result is promoted first.

Only one thread computes a lazy value: it changes the state with an atomic operation,
and the other ones wait for the result, as for the tasks. There is no deadlock: a value
does not depend on its own result, and the computation cannot be abandoned, because
`lazy t` must not have the effect `CallCC`. The values of
the files are promoted when they are defined, so they can be read without any test.

Parallel lazy values
--------------------

`parallel t` is like `lazy t`, but the evaluation of `t` may start immediately in
another thread. To force it is to wait for the result.

**Type.** The type of `parallel t` is included in the type of `lazy t`. A function that
forces a lazy value can be used with a parallel one, and does not need to know how it
is computed. A function can also ask for a parallel value.

There is no new condition on `lazy t`. In `parallel t`, `t` may be evaluated at any
time, and even if the value is never forced, so it must have no effect (`CallCC`,
`Loop` or `print`). To force a parallel value has no effect either.

The two terms are equivalent when both are allowed: `parallel t ≡ lazy t`.

**Workers.** There is one thread for each processor, or `PML_WORKERS` of them. They are
started at the beginning. Each of them has a list of tasks. `parallel t` creates a block,
with the state *waiting*, and adds it to the list of the current thread. A thread without
work takes the oldest task of its own list, or steals the oldest one of another thread.
The state is changed with an atomic operation:

- *done*: forcing the value only reads it;
- *waiting*: the thread that forces it takes the task and computes it itself, as
  for `lazy`. Nobody waits;
- *running*: we have to wait for the result. The thread does something else in the
  meantime, in another stack.

**Stacks.** A *fiber* is a stack with a task that has been started. All the fibers of a
thread use its minor heaps, and they always stay in this thread: their stacks contain a
lot of pointers to these heaps. Only the tasks which are not started are stolen. To
change of fiber is to save a few registers.

- The state of a lazy value contains the number of the fiber that computes it, which has
  the list of those that wait for its results. So the thread that writes a result knows
  which fibers can continue.
- When a fiber waits or has finished, its thread continues the first of its fibers that
  has its result. If there is none, it starts a task: one of its own, or one of the
  thread that computes the result, or one of any thread. Otherwise, it looks for one during
  a few dozen microseconds before it sleeps: to wake a thread up takes longer than that.
- A running fiber is never interrupted. There is no deadlock, because a value does not
  depend on its own result.
- At most four fibers of a thread wait. If a thread started all the tasks, and they had to
  wait, the other threads could not help it to finish them.
- A collection visits the stacks of all the fibers of the thread. It finds nothing new in
  a stack that did not run since the last ones, as explained above.

**Memory.** To steal a task is to read a shared block, as described above. The worker
holds the minor heap that contains the task, and what it uses is not copied. The
owner of the task does nothing.


Tests
-----

- `PML_GC=stress`: a collection at each allocation. The static heap is filled with
  a special value when it is emptied, to detect a value which has been forgotten
  in a frame.
- The programs of `tests/compute` must give the same results as the interpreter in
  this mode.
- `tests/gc/stress.sh SECONDS THREADS SEED`: random test of compiled programs, with
  random pauses before the atomic accesses, and different sizes of heaps and numbers of
  threads. `tests/gc/stress.pml` creates values that contain a hash, lazy ones that are
  shared by several threads, tasks and continuations. It is compiled again with each seed,
  and must give the same result as with one thread. The CI workflow can be started by hand
  to run it, with a duration and a number of threads.
- `PML_GC=stats`: number of collections, size of what is promoted, longest pause.
- `PML_GC=waiting=N`: a thread takes no other task when `N` of its ones wait (4 by default, at most 256).
- `PML_TRACE=FILE`: write what each thread does and when, with the address of the function
  that contains the word `parallel`. `bench/trace.py` draws a chart with their names, and
  `bench/parallel.py` also uses it.
