The garbage collector of compiled programs
==========================================

This document describes the garbage collector (GC) of the programs produced by
`pml -c`.

Goals:

- allocation is only an addition and a comparison;
- few objects are promoted to the major heap, and each of them is copied once;
- the code is portable C, without assembly code, and `save`/`restore` still work;
- a program without mutable data does not pay for a write barrier;
- several threads can run in parallel, and none of them has to stop the others.

The GC relies on two properties of PML:

- **Values are immutable**, except lazy values and arrays. A block only
  points to blocks that are older than itself, and two copies of an immutable
  block can be used one for the other.
- **The flow graph** tells, for each place in the program, all the blocks that
  may be found there.


Blocks
------

A value is a word: an odd integer (constructor without argument), or a pointer
to a block. In the minor heaps, a word `W` is stored just before each block. The
program never reads it:

    W        scan code of the block, or its new address when it has been moved
    ------
    fields   (with the index of the constructor in the first one, if needed)

The *scan code* is a number in a table of functions produced by the compiler. The
function visits the values of the block. It knows the size of the block and which
fields are not values, so a block can contain machine integers or floats.

`W` also contains a mark bit. Since the new address is written in `W`, and not in
the fields, **the old copy of a block can still be read** by a program that has
not seen the new address. The index of the constructor must be in the fields for
the same reason.

In the major heap, there is no `W` if the scan code of a block is always known
from the place where its address is found.


Polymorphism
------------

The scan code of a function like `fold_left` cannot know the type of its
arguments, but we do not need to give it this type at run time. For each place (a
field of a block, or a variable in a stack frame), the flow graph gives the
blocks that may be there:

- they all have the same scan code: it is written in the scan code of the block
  or frame that contains this place;
- there are several scan codes: it must be read in the block. The blocks which
  may be in such a place keep a word `W` in the major heap.

This is decided for each creation node of the graph, hence for all the blocks
created there. For instance, if some unary integers are used in a polymorphic
place, the blocks `S[n]` which may flow there keep `W`.

A place that contains both machine integers and pointers is not possible: the
integers have to be boxed when they flow to such a place.


Shadow stack
------------

The GC moves blocks, so it must find, and update, all the values which are used by
the functions being executed. C gives no access to its frames: the compiler may keep
a value in a register or anywhere in the stack. We use a second stack, the *shadow
stack*, which only contains values and scan codes. There is one for each thread.

A C function which may allocate has an additional argument, the top of the shadow
stack. Around a call that may allocate, the values used after the call are written
there, followed by a scan code, and read again afterwards:

    static val mul(val n, val m, val *top) {
      if (IS_ATOMIC(n)) return ATOM(1);
      top[0] = m; top[1] = SCAN_1;
      val t = mul(F(n)[0], m, top + 2);
      m = top[0];
      return add(m, t, top);
    }

- The values pushed for one call are a *frame*. The scan code tells the size of the
  frame and what it contains. It depends on the call, not only on the function: the
  frame contains exactly the values that are alive during this call.
- If no value is alive after the call, nothing is written and `top` is given to the
  called function. This is always the case for a tail call, which remains a jump.
- A function that never allocates does not have this argument. This is computed on
  the graph of calls (an unknown call may allocate).
- An allocation may also start the GC. The frame is only written in this case, in the
  code which is executed when the heap is full.
- The allocations of a block of code without calls are grouped: only one comparison,
  and the GC never sees a block which is not initialised. This is also what makes
  recursive closures possible without any barrier.

A C compiler already has to save in its stack the values used after a call, so the
cost is small. The page after the end of the shadow stack is not accessible, to
detect an overflow without any test.

**Deep recursion.** The GC visits the shadow stack from the top. A frame is not
modified while the function called from it is running. When all its values are in the
major heap, they remain there, and the minor collections do not need it any more.
After a collection, a frame is *clean* if it only contains such values and if the
frame below is clean. This is written in one bit of the scan code, which is written
again if the frame is used for another call. The next collections stop at the first
clean frame. A frame is clean after at most two collections, so a deep stack is not
visited again and again. (The major GC still has to visit all of it.)


Continuations
-------------

`save` copies the C stack and the shadow stack down to the enclosing `delim`.
`restore` writes both back at the same addresses.

The GC visits the copy of the shadow stack like the shadow stack itself. The copy of
the C stack may contain old addresses, but they are never used: the program reads its
values in the shadow stack after each call.

A copy is allocated in the major heap. It may point to the minor heaps, so it is
visited by the next minor collections until it is clean.


Minor heaps
-----------

There are two minor heaps:

- the **active** heap, where the program allocates;
- the **static** heap, which was active before the last collection.

A minor collection starts when the active heap is full. It promotes the living
blocks of the static heap, which is then empty. The blocks of the active heap do
not move:

1. The roots are visited: the shadow stack, the structures of the files, the
   continuations and the grey values.
2. To visit a value:
   - it is atomic or in the major heap: nothing to do;
   - it is in the active heap: if it is not marked, mark it and visit its fields;
   - it is in the static heap: if `W` is an address, the value is replaced by this
     address. Otherwise the block is copied in the major heap, the address of the
     copy is written in `W`, and the fields of the copy are visited.
3. The active heap becomes the static heap. The static heap becomes the active
   heap, and it is empty.

Blocks to visit are kept in a list and not in the C stack.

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

`PML_GC` can select two other policies, to compare (see `bench/gc.sh`):

- `heaps=1`: a single minor heap, whose living blocks are promoted immediately;
- `heaps=3`: the living blocks of the active heap are copied in the static heap,
  which is not visited: a write in one of its blocks adds the block to a list. When
  the static heap is full, both heaps are collected, and only the blocks of the
  static heap are promoted. A third heap receives the blocks of the active heap.

The mark bits are not cleared. A block is marked when it is in the active heap,
and the bit is not used any more when this heap becomes static.


### Size of the minor heaps

Each thread chooses the size of its own heaps. The cost of a minor collection is the
number of visited words divided by the number of words allocated since the previous
one. The size is chosen after each collection:

- the cost is below a threshold: the size decreases;
- otherwise, the best size is searched by trichotomy with the sizes and the costs of
  the last three collections. If two costs are similar, the smaller size is better:
  a program that really needs all its blocks gains nothing with a bigger heap.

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
forgotten when it starts, or when it is finished if several threads may compute it:
the size in `W` is changed to keep only the result.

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

While the major GC is marking, the barrier has something more to do (see below).


Major heap
----------

A mark and sweep collector, as in OCaml, which does not move blocks:

- The blocks are in pages, and a page contains blocks of a single size. The size
  of a block is known from its page, so the sweep does not need `W`.
- The marks are in a table at the beginning of the page. No bit is needed in the
  blocks.
- Big blocks are allocated alone.

This heap is not compacted.

**The major GC runs in its own thread**, at the same time as the program. This is
simple for immutable blocks, because they do not change while they are visited. A
cycle has three phases:

1. *Roots.* Each thread gives its roots at its next minor collection: all the
   pointers to the major heap found in its shadow stack (clean frames too), in the living
   blocks of its minor heaps and in the blocks of other threads that it uses. The GC
   already marks what it has received.
2. *Mark.* The GC visits everything that can be reached. The blocks promoted during
   the first two phases are marked. This phase ends when there is nothing left to
   visit, and when each thread has done a minor collection since then without giving
   anything new.
3. *Sweep.* The pages are swept one by one, and given back to the threads. A thread
   owns the pages where it promotes blocks, so it does not need any lock.

If a thread sleeps, its shadow stack does not change and the thread of the GC visits them.

**Mutable blocks** may change while the GC visits them. The write barrier marks:

- the *old value* of the field, during the first two phases. Otherwise a value could
  be moved from a field that is not visited yet to a field that has already been
  visited, and be lost;
- also the *new value*, during the phase of the roots, because some threads have given
  their roots and others have not.

A write never waits, even if the GC is visiting the block, and a big array can be
visited in several parts. (To lock the block during the visit would not be enough: a
value can also be moved between two different blocks.) The old value is read and
replaced by a single atomic exchange if the block is shared.

**Speed.** Each minor collection adds the size of what it promoted to a counter,
which wakes the GC up. The GC tries to finish its cycle before the heap grows by a
given ratio. If it is late, the heap grows. Above a second limit, a thread that has
finished a minor collection waits until the GC has made some progress. It has
already given its roots, so the GC never waits for it.


Several threads
---------------

All the state of the GC is in a structure, and never in global variables. There is
one structure for each thread, with its minor heaps. The major heap is shared.

**A thread can use young values of another one.** They are not copied when they are
shared. Two copies of an immutable block are equivalent, and the new address is not
written in a field, so a thread `B` can read a block of `A` even after `A` has promoted
it. The old memory only has to be kept as long as somebody may read it:

- After a collection of `A`, its static heap is *retired*, and `A` uses another heap.
  Nobody waits.
- `B` can only find a first pointer to a minor heap of `A` by reading a mutable block
  that both can see, or by stealing a task. It then notes that it *holds* this heap.
  Reading the fields of immutable blocks needs no test.
- At its next collection, `B` replaces the addresses of the blocks of other threads
  that it uses by their new addresses. If a block has not been promoted yet, `B`
  promotes it, with what it contains: the copy is made first, then its address is
  written in `W` with an atomic compare-and-swap, and the first thread wins. After
  that, `B` does not hold any heap.

A retired heap is used again when nobody holds it. A heap may contain pointers to
other minor heaps, so it also retains them while it is itself held:

- the heaps that its thread was holding when it was active;
- the heap that was static when it was active.

A thread also retains the heaps that its own active and static heaps may point to.
This is a small graph with a few heaps, not a graph of blocks.

A grey value is in a block that several threads can see. When a thread writes in such
a block a pointer to its own minor heap, it adds the field to its list, and updates
it when the value is promoted. When it writes a value that belongs to another
thread, it promotes it first: this value may already be dead for its owner.

To hold a heap, `B` reads the field, notes the heap, and reads the field again. If it
has not changed, the heap was not free, because the owner updates its grey values
before its heap can be used again.

The flow graph tells which lazy values and arrays may be seen by several threads.
They are allocated in the major heap, so they never move, and there is only one copy
to read and to write. Their reads and writes are atomic. The others only have the
barrier described above.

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

**Workers.** The threads are started at the beginning, and a worker keeps its minor heaps
when it has finished a task. The number of threads that run together is the number of
processors, or the value of `PML_WORKERS`. Each of
them has a list of tasks. `parallel t` creates a block, with the state *waiting*,
and adds it to the list of the current worker. A worker without work steals the
oldest task of another one. The state is changed with an atomic operation:

- *done*: forcing the value only reads it;
- *waiting*: the thread that forces it takes the task and computes it itself, as
  for `lazy`. Nobody waits;
- *running* in another worker: we have to wait. No other task can be executed on
  the same stack in the meantime, because this task could need the one which is
  waiting below. The thread sleeps, and another one is started if a processor is
  free.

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
- `PML_GC=stats`: number of collections, size of what is promoted, longest pause.
