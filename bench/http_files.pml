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
include lib.http
include lib.http_server

val main : {} =
  try fail {
    serve { ip = any_ip, port = 8080u16 } 3 18446744073709551615u64 { patience = 30000u64, max_body = 1000000u64, idle = 18446744073709551615u64 }
      (fun p { print_str (concat ("port " :: decimal (u16_to_u64 p) :: "\n" :: [])) }) (file_in "site") fail }
  with e { print_str (error_name e) }
