let (sha512_block_data_order_start_address, sha512_block_data_order_dump) =
  Elf.symbol_contents ~section_name:".symtab" "sha512_block_data_order_nohw" elf;;
let sha512_block_data_order_bytes =
  (Elf.uint32_list_of_data sha512_block_data_order_dump);;
