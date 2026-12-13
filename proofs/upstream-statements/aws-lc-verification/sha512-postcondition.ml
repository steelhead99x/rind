let loop_postcondition =
  let open State in
  let open Sha512_block_data_order_init in
  Assert
    ("sha512_block_data_order_loop_postcondition",
     (fun s ->
        (let n = Cryptol.CryBV(num_blocks) in 
         let input = Cryptol.CryMem(input_region.memory) in
         let ctx_flat = Cryptol.join "0x8" "0x40" Cryptol.Bit (Cryptol.toCry2Dim ctx) in
         let spec_digest = (Cryptol.rev_digest_blocks 
                             (Sha2.processblocks_rec ctx_flat n input)) in
         let (_, impl_digest) =
           (encapsulate ~name:"SHA512_BLK_IMPL"
              (read_mem_data 64 (State.make_pointer (sb 64 "ctx_base")) s))
         in
         (band_list
            [(bveq 64 (input_ptr s).offset (end_of_input_ptr s).offset);
             (bveq 512 impl_digest spec_digest)]))));;

add_assertion ~loop_id:0 loop_postcondition
  ~solver_options:Smtverify.all_checks_solver_defaults
  LoopPostCondition;;
