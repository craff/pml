// The addresses of the version 6 of IP, and the names of machines.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint8
include lib.uint16
include lib.int32
include lib.list
include lib.array
include lib.string
include lib.string_print
include lib.error
include lib.file
include lib.socket
include lib.poll
include lib.host

val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }

val same : ip ⇒ ip ⇒ bool = fun a b { a.high =? b.high && a.low =? b.low }
val rec has_ip : ip ⇒ list⟨ip⟩ ⇒ bool = fun a l {
  case l { [] → false | b :: l → if same a b { true } else { has_ip a l } } }
val is_one : list⟨ip⟩ ⇒ ip ⇒ bool = fun l a { case l { [] → false | b :: _ → same a b } }

// A client at the address [b] finds the server which listens at the address [a].
val meet : ip ⇒ ip ⇒ fails⟨io_error⟩ →ꜝ {} = fun a b fail {
  let p = new_poll fail; let l = listen { ip = a, port = 0u16 } fail; let port = port_of l fail;
  let c = connect { ip = b, port = port } fail; watch p l 1u64 fail; expect p l 1u64 Receive fail;
  let _ = wait p 10000i32 fail; connected c fail;
  case accept l fail { Later → test false | Done[s] → test true; close_socket s };
  close_socket c; close_socket l; close_poll p }

val main : {} =
  try fail {
    let l = addresses_of "127.0.0.1" fail; test (is_one l localhost);
    let l = addresses_of "::1" fail; test (is_one l localhost6);
    let l = addresses_of "::ffff:1.2.3.4" fail; test (is_one l (ipv4 1u8 2u8 3u8 4u8));
    let l = addresses_of "2001:db8::a:b" fail;
    test (is_one l { high = 2306139568115548160u64, low = 655371u64 });
    let l = addresses_of "localhost" fail; test (has_ip localhost l || has_ip localhost6 l);
    meet localhost localhost fail; meet any_ip localhost fail }
  with e { print_str (error_name e) };
  // a machine may have only the version 4
  try fail { let l = listen { ip = localhost6, port = 0u16 } fail; close_socket l;
             catch_io (fun fail { meet localhost6 localhost6 fail; meet any_ip6 localhost6 fail; meet any_ip6 localhost fail })
                       (fun e { print_str (error_name e) }) }
  with e { test true }
