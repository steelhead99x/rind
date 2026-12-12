let state =
  Sha512_block_data_order_init.sha512_block_data_order_init_state
    ~num_blocks:num_blocks
    ~ctx_base:ctx_base
    ~ctx:(Some ctx)
    ~input_base:input_base
    ~input:None
    "State initialized for sha512_block_data_order.";;
