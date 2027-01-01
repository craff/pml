// A server that gives always the same page. To measure it, for instance with wrk:
//   pml -O2 -c bench/http_server.pml -o http_server && ./http_server &
//   wrk -t 2 -c 100 -d 10 http://127.0.0.1:8080/
include lib.bool
include lib.list
include lib.nat
include lib.uint64
include lib.uint16
include lib.uint8
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.socket
include lib.scheduler
include lib.stop
include lib.http
include lib.http_server

val main : {} =
  try fail {
    let limits : limits = { patience = 30000u64, max_body = 1000000u64, idle = never }; let stop = new_stop fail; stop_on_interrupt stop;
    let hello = page "<!DOCTYPE html>\n<html lang=\"en\"><head><title>PML</title></head><body><p>Hello from PML.</p></body></html>\n";
    let service : service = { limits = limits, handler = fun q { if str_equal q.path "/" { Page[hello] } else { Page[error_page 404u64] } }, stop = stop };
    serve { ip = any_ip, port = 8080u16 } 3 never service (fun p { print_str (concat ("port " :: decimal (u16_to_u64 p) :: "\n" :: [])) }) fail; close_stop stop }
  with e { print_str (error_name e) }
