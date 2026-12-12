  let state =
    State.add_separate_mem_region
      ~name:"ctx_region" ~aw:64 ~dw:64
      ~base_addr:ctx_base ~size:(cb 64 (digest_size / 8))
      ~alignment:8
      state
  in
  let state =
    State.add_separate_mem_region
      ~name:"input_region" ~aw:64 ~dw:64
      ~base_addr:input_base
      ~size:num_bytes
      ~alignment:8
      state
  in
