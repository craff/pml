// A server of the files of the directory [site], where it is started:
//   pml -O2 -c bench/http_files.pml -o http_files && ./http_files
include lib.nat
include lib.uint64
include lib.uint16
include lib.uint8
include lib.list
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
    let service : service = { limits = limits, handler = file_in "site", stop = stop };
    serve { ip = any_ip, port = 8080u16 } 3 never service (fun p { print_str (concat ("port " :: decimal (u16_to_u64 p) :: "\n" :: [])) }) fail; close_stop stop }
  with e { print_str (error_name e) }
