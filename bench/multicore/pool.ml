(* Tasks for the parallel programs, as in pool.h: a shared stack of tasks, and a thread that
   waits for a result runs other tasks. The number of threads is given by PML_WORKERS. *)
let mutex = Mutex.create ()
let changed = Condition.create ()
let tasks = ref []
let stopped = ref false

let fork_task f =
  let result = ref None in
  let task () =
    let x = f () in
    Mutex.lock mutex;
    result := Some x;
    Condition.broadcast changed;
    Mutex.unlock mutex
  in
  Mutex.lock mutex;
  tasks := task :: !tasks;
  Condition.signal changed;
  Mutex.unlock mutex;
  (task, result)
let fork f = snd (fork_task f)

(* Run tasks until [finished ()]. *)
let work finished =
  Mutex.lock mutex;
  while not (finished ()) do
    match !tasks with
    | []      -> Condition.wait changed mutex
    | task::l ->
       tasks := l;
       Mutex.unlock mutex; task (); Mutex.lock mutex
  done;
  Mutex.unlock mutex

let join result =
  work (fun () -> Option.is_some !result);
  Option.get !result

(* The same for a result of [fork_task], but only its task is run by this thread: another one could need the task
   that waits. *)
let join_only (task, result) =
  Mutex.lock mutex;
  if List.memq task !tasks then begin
    tasks := List.filter (fun t -> t != task) !tasks;
    Mutex.unlock mutex; task (); Mutex.lock mutex
  end;
  while Option.is_none !result do Condition.wait changed mutex done;
  Mutex.unlock mutex;
  Option.get !result

(* The same as [Array.init], with a task for [size] elements. *)
let init n size f =
  let block c =
    fork (fun () -> Array.init (min size (n - c * size)) (fun i -> f (c * size + i))) in
  let blocks = Array.init ((n + size - 1) / size) block in
  Array.concat (List.map join (Array.to_list blocks))

(* [f 0], …, [f (n-1)], with a task for [size] of them. *)
let iter n size f =
  let block c = fork (fun () ->
    for i = c * size to min n ((c + 1) * size) - 1 do f i done) in
  let blocks = Array.init ((n + size - 1) / size) block in
  Array.iter join blocks

let run f =
  let n = try int_of_string (Sys.getenv "PML_WORKERS")
          with _ -> Domain.recommended_domain_count () in
  let domains = List.init (n - 1) (fun _ -> Domain.spawn (fun () -> work (fun () -> !stopped))) in
  f ();
  Mutex.lock mutex;
  stopped := true;
  Condition.broadcast changed;
  Mutex.unlock mutex;
  List.iter Domain.join domains
