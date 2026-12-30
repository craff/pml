// Print characters and strings. The language can only print constants, so there is one case for
// each character.
include lib.bool
include lib.uint64
include lib.uint8
include lib.array
include lib.index
include lib.array_ops
include lib.string

val print_char : char ⇒ {} = fun c {
  if c <₈ 128u8 {
    if c <₈ 64u8 {
      if c <₈ 32u8 {
        if c <₈ 16u8 {
          if c <₈ 8u8 {
            if c <₈ 4u8 {
              if c <₈ 2u8 {
                if c <₈ 1u8 { print "\x00" } else { print "\x01" }
              } else {
                if c <₈ 3u8 { print "\x02" } else { print "\x03" }
              }
            } else {
              if c <₈ 6u8 {
                if c <₈ 5u8 { print "\x04" } else { print "\x05" }
              } else {
                if c <₈ 7u8 { print "\x06" } else { print "\x07" }
              }
            }
          } else {
            if c <₈ 12u8 {
              if c <₈ 10u8 {
                if c <₈ 9u8 { print "\x08" } else { print "\t" }
              } else {
                if c <₈ 11u8 { print "\n" } else { print "\x0b" }
              }
            } else {
              if c <₈ 14u8 {
                if c <₈ 13u8 { print "\x0c" } else { print "\r" }
              } else {
                if c <₈ 15u8 { print "\x0e" } else { print "\x0f" }
              }
            }
          }
        } else {
          if c <₈ 24u8 {
            if c <₈ 20u8 {
              if c <₈ 18u8 {
                if c <₈ 17u8 { print "\x10" } else { print "\x11" }
              } else {
                if c <₈ 19u8 { print "\x12" } else { print "\x13" }
              }
            } else {
              if c <₈ 22u8 {
                if c <₈ 21u8 { print "\x14" } else { print "\x15" }
              } else {
                if c <₈ 23u8 { print "\x16" } else { print "\x17" }
              }
            }
          } else {
            if c <₈ 28u8 {
              if c <₈ 26u8 {
                if c <₈ 25u8 { print "\x18" } else { print "\x19" }
              } else {
                if c <₈ 27u8 { print "\x1a" } else { print "\x1b" }
              }
            } else {
              if c <₈ 30u8 {
                if c <₈ 29u8 { print "\x1c" } else { print "\x1d" }
              } else {
                if c <₈ 31u8 { print "\x1e" } else { print "\x1f" }
              }
            }
          }
        }
      } else {
        if c <₈ 48u8 {
          if c <₈ 40u8 {
            if c <₈ 36u8 {
              if c <₈ 34u8 {
                if c <₈ 33u8 { print " " } else { print "!" }
              } else {
                if c <₈ 35u8 { print "\"" } else { print "#" }
              }
            } else {
              if c <₈ 38u8 {
                if c <₈ 37u8 { print "$" } else { print "%" }
              } else {
                if c <₈ 39u8 { print "&" } else { print "'" }
              }
            }
          } else {
            if c <₈ 44u8 {
              if c <₈ 42u8 {
                if c <₈ 41u8 { print "(" } else { print ")" }
              } else {
                if c <₈ 43u8 { print "*" } else { print "+" }
              }
            } else {
              if c <₈ 46u8 {
                if c <₈ 45u8 { print "," } else { print "-" }
              } else {
                if c <₈ 47u8 { print "." } else { print "/" }
              }
            }
          }
        } else {
          if c <₈ 56u8 {
            if c <₈ 52u8 {
              if c <₈ 50u8 {
                if c <₈ 49u8 { print "0" } else { print "1" }
              } else {
                if c <₈ 51u8 { print "2" } else { print "3" }
              }
            } else {
              if c <₈ 54u8 {
                if c <₈ 53u8 { print "4" } else { print "5" }
              } else {
                if c <₈ 55u8 { print "6" } else { print "7" }
              }
            }
          } else {
            if c <₈ 60u8 {
              if c <₈ 58u8 {
                if c <₈ 57u8 { print "8" } else { print "9" }
              } else {
                if c <₈ 59u8 { print ":" } else { print ";" }
              }
            } else {
              if c <₈ 62u8 {
                if c <₈ 61u8 { print "<" } else { print "=" }
              } else {
                if c <₈ 63u8 { print ">" } else { print "?" }
              }
            }
          }
        }
      }
    } else {
      if c <₈ 96u8 {
        if c <₈ 80u8 {
          if c <₈ 72u8 {
            if c <₈ 68u8 {
              if c <₈ 66u8 {
                if c <₈ 65u8 { print "@" } else { print "A" }
              } else {
                if c <₈ 67u8 { print "B" } else { print "C" }
              }
            } else {
              if c <₈ 70u8 {
                if c <₈ 69u8 { print "D" } else { print "E" }
              } else {
                if c <₈ 71u8 { print "F" } else { print "G" }
              }
            }
          } else {
            if c <₈ 76u8 {
              if c <₈ 74u8 {
                if c <₈ 73u8 { print "H" } else { print "I" }
              } else {
                if c <₈ 75u8 { print "J" } else { print "K" }
              }
            } else {
              if c <₈ 78u8 {
                if c <₈ 77u8 { print "L" } else { print "M" }
              } else {
                if c <₈ 79u8 { print "N" } else { print "O" }
              }
            }
          }
        } else {
          if c <₈ 88u8 {
            if c <₈ 84u8 {
              if c <₈ 82u8 {
                if c <₈ 81u8 { print "P" } else { print "Q" }
              } else {
                if c <₈ 83u8 { print "R" } else { print "S" }
              }
            } else {
              if c <₈ 86u8 {
                if c <₈ 85u8 { print "T" } else { print "U" }
              } else {
                if c <₈ 87u8 { print "V" } else { print "W" }
              }
            }
          } else {
            if c <₈ 92u8 {
              if c <₈ 90u8 {
                if c <₈ 89u8 { print "X" } else { print "Y" }
              } else {
                if c <₈ 91u8 { print "Z" } else { print "[" }
              }
            } else {
              if c <₈ 94u8 {
                if c <₈ 93u8 { print "\\" } else { print "]" }
              } else {
                if c <₈ 95u8 { print "^" } else { print "_" }
              }
            }
          }
        }
      } else {
        if c <₈ 112u8 {
          if c <₈ 104u8 {
            if c <₈ 100u8 {
              if c <₈ 98u8 {
                if c <₈ 97u8 { print "`" } else { print "a" }
              } else {
                if c <₈ 99u8 { print "b" } else { print "c" }
              }
            } else {
              if c <₈ 102u8 {
                if c <₈ 101u8 { print "d" } else { print "e" }
              } else {
                if c <₈ 103u8 { print "f" } else { print "g" }
              }
            }
          } else {
            if c <₈ 108u8 {
              if c <₈ 106u8 {
                if c <₈ 105u8 { print "h" } else { print "i" }
              } else {
                if c <₈ 107u8 { print "j" } else { print "k" }
              }
            } else {
              if c <₈ 110u8 {
                if c <₈ 109u8 { print "l" } else { print "m" }
              } else {
                if c <₈ 111u8 { print "n" } else { print "o" }
              }
            }
          }
        } else {
          if c <₈ 120u8 {
            if c <₈ 116u8 {
              if c <₈ 114u8 {
                if c <₈ 113u8 { print "p" } else { print "q" }
              } else {
                if c <₈ 115u8 { print "r" } else { print "s" }
              }
            } else {
              if c <₈ 118u8 {
                if c <₈ 117u8 { print "t" } else { print "u" }
              } else {
                if c <₈ 119u8 { print "v" } else { print "w" }
              }
            }
          } else {
            if c <₈ 124u8 {
              if c <₈ 122u8 {
                if c <₈ 121u8 { print "x" } else { print "y" }
              } else {
                if c <₈ 123u8 { print "z" } else { print "{" }
              }
            } else {
              if c <₈ 126u8 {
                if c <₈ 125u8 { print "|" } else { print "}" }
              } else {
                if c <₈ 127u8 { print "~" } else { print "\x7f" }
              }
            }
          }
        }
      }
    }
  } else {
    if c <₈ 192u8 {
      if c <₈ 160u8 {
        if c <₈ 144u8 {
          if c <₈ 136u8 {
            if c <₈ 132u8 {
              if c <₈ 130u8 {
                if c <₈ 129u8 { print "\x80" } else { print "\x81" }
              } else {
                if c <₈ 131u8 { print "\x82" } else { print "\x83" }
              }
            } else {
              if c <₈ 134u8 {
                if c <₈ 133u8 { print "\x84" } else { print "\x85" }
              } else {
                if c <₈ 135u8 { print "\x86" } else { print "\x87" }
              }
            }
          } else {
            if c <₈ 140u8 {
              if c <₈ 138u8 {
                if c <₈ 137u8 { print "\x88" } else { print "\x89" }
              } else {
                if c <₈ 139u8 { print "\x8a" } else { print "\x8b" }
              }
            } else {
              if c <₈ 142u8 {
                if c <₈ 141u8 { print "\x8c" } else { print "\x8d" }
              } else {
                if c <₈ 143u8 { print "\x8e" } else { print "\x8f" }
              }
            }
          }
        } else {
          if c <₈ 152u8 {
            if c <₈ 148u8 {
              if c <₈ 146u8 {
                if c <₈ 145u8 { print "\x90" } else { print "\x91" }
              } else {
                if c <₈ 147u8 { print "\x92" } else { print "\x93" }
              }
            } else {
              if c <₈ 150u8 {
                if c <₈ 149u8 { print "\x94" } else { print "\x95" }
              } else {
                if c <₈ 151u8 { print "\x96" } else { print "\x97" }
              }
            }
          } else {
            if c <₈ 156u8 {
              if c <₈ 154u8 {
                if c <₈ 153u8 { print "\x98" } else { print "\x99" }
              } else {
                if c <₈ 155u8 { print "\x9a" } else { print "\x9b" }
              }
            } else {
              if c <₈ 158u8 {
                if c <₈ 157u8 { print "\x9c" } else { print "\x9d" }
              } else {
                if c <₈ 159u8 { print "\x9e" } else { print "\x9f" }
              }
            }
          }
        }
      } else {
        if c <₈ 176u8 {
          if c <₈ 168u8 {
            if c <₈ 164u8 {
              if c <₈ 162u8 {
                if c <₈ 161u8 { print "\xa0" } else { print "\xa1" }
              } else {
                if c <₈ 163u8 { print "\xa2" } else { print "\xa3" }
              }
            } else {
              if c <₈ 166u8 {
                if c <₈ 165u8 { print "\xa4" } else { print "\xa5" }
              } else {
                if c <₈ 167u8 { print "\xa6" } else { print "\xa7" }
              }
            }
          } else {
            if c <₈ 172u8 {
              if c <₈ 170u8 {
                if c <₈ 169u8 { print "\xa8" } else { print "\xa9" }
              } else {
                if c <₈ 171u8 { print "\xaa" } else { print "\xab" }
              }
            } else {
              if c <₈ 174u8 {
                if c <₈ 173u8 { print "\xac" } else { print "\xad" }
              } else {
                if c <₈ 175u8 { print "\xae" } else { print "\xaf" }
              }
            }
          }
        } else {
          if c <₈ 184u8 {
            if c <₈ 180u8 {
              if c <₈ 178u8 {
                if c <₈ 177u8 { print "\xb0" } else { print "\xb1" }
              } else {
                if c <₈ 179u8 { print "\xb2" } else { print "\xb3" }
              }
            } else {
              if c <₈ 182u8 {
                if c <₈ 181u8 { print "\xb4" } else { print "\xb5" }
              } else {
                if c <₈ 183u8 { print "\xb6" } else { print "\xb7" }
              }
            }
          } else {
            if c <₈ 188u8 {
              if c <₈ 186u8 {
                if c <₈ 185u8 { print "\xb8" } else { print "\xb9" }
              } else {
                if c <₈ 187u8 { print "\xba" } else { print "\xbb" }
              }
            } else {
              if c <₈ 190u8 {
                if c <₈ 189u8 { print "\xbc" } else { print "\xbd" }
              } else {
                if c <₈ 191u8 { print "\xbe" } else { print "\xbf" }
              }
            }
          }
        }
      }
    } else {
      if c <₈ 224u8 {
        if c <₈ 208u8 {
          if c <₈ 200u8 {
            if c <₈ 196u8 {
              if c <₈ 194u8 {
                if c <₈ 193u8 { print "\xc0" } else { print "\xc1" }
              } else {
                if c <₈ 195u8 { print "\xc2" } else { print "\xc3" }
              }
            } else {
              if c <₈ 198u8 {
                if c <₈ 197u8 { print "\xc4" } else { print "\xc5" }
              } else {
                if c <₈ 199u8 { print "\xc6" } else { print "\xc7" }
              }
            }
          } else {
            if c <₈ 204u8 {
              if c <₈ 202u8 {
                if c <₈ 201u8 { print "\xc8" } else { print "\xc9" }
              } else {
                if c <₈ 203u8 { print "\xca" } else { print "\xcb" }
              }
            } else {
              if c <₈ 206u8 {
                if c <₈ 205u8 { print "\xcc" } else { print "\xcd" }
              } else {
                if c <₈ 207u8 { print "\xce" } else { print "\xcf" }
              }
            }
          }
        } else {
          if c <₈ 216u8 {
            if c <₈ 212u8 {
              if c <₈ 210u8 {
                if c <₈ 209u8 { print "\xd0" } else { print "\xd1" }
              } else {
                if c <₈ 211u8 { print "\xd2" } else { print "\xd3" }
              }
            } else {
              if c <₈ 214u8 {
                if c <₈ 213u8 { print "\xd4" } else { print "\xd5" }
              } else {
                if c <₈ 215u8 { print "\xd6" } else { print "\xd7" }
              }
            }
          } else {
            if c <₈ 220u8 {
              if c <₈ 218u8 {
                if c <₈ 217u8 { print "\xd8" } else { print "\xd9" }
              } else {
                if c <₈ 219u8 { print "\xda" } else { print "\xdb" }
              }
            } else {
              if c <₈ 222u8 {
                if c <₈ 221u8 { print "\xdc" } else { print "\xdd" }
              } else {
                if c <₈ 223u8 { print "\xde" } else { print "\xdf" }
              }
            }
          }
        }
      } else {
        if c <₈ 240u8 {
          if c <₈ 232u8 {
            if c <₈ 228u8 {
              if c <₈ 226u8 {
                if c <₈ 225u8 { print "\xe0" } else { print "\xe1" }
              } else {
                if c <₈ 227u8 { print "\xe2" } else { print "\xe3" }
              }
            } else {
              if c <₈ 230u8 {
                if c <₈ 229u8 { print "\xe4" } else { print "\xe5" }
              } else {
                if c <₈ 231u8 { print "\xe6" } else { print "\xe7" }
              }
            }
          } else {
            if c <₈ 236u8 {
              if c <₈ 234u8 {
                if c <₈ 233u8 { print "\xe8" } else { print "\xe9" }
              } else {
                if c <₈ 235u8 { print "\xea" } else { print "\xeb" }
              }
            } else {
              if c <₈ 238u8 {
                if c <₈ 237u8 { print "\xec" } else { print "\xed" }
              } else {
                if c <₈ 239u8 { print "\xee" } else { print "\xef" }
              }
            }
          }
        } else {
          if c <₈ 248u8 {
            if c <₈ 244u8 {
              if c <₈ 242u8 {
                if c <₈ 241u8 { print "\xf0" } else { print "\xf1" }
              } else {
                if c <₈ 243u8 { print "\xf2" } else { print "\xf3" }
              }
            } else {
              if c <₈ 246u8 {
                if c <₈ 245u8 { print "\xf4" } else { print "\xf5" }
              } else {
                if c <₈ 247u8 { print "\xf6" } else { print "\xf7" }
              }
            }
          } else {
            if c <₈ 252u8 {
              if c <₈ 250u8 {
                if c <₈ 249u8 { print "\xf8" } else { print "\xf9" }
              } else {
                if c <₈ 251u8 { print "\xfa" } else { print "\xfb" }
              }
            } else {
              if c <₈ 254u8 {
                if c <₈ 253u8 { print "\xfc" } else { print "\xfd" }
              } else {
                if c <₈ 255u8 { print "\xfe" } else { print "\xff" }
              }
            }
          }
        }
      }
    }
  }
}
val print_str : str ⇒ {} = fun s { array_iter index_u64 print_char s }
