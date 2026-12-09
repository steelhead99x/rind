let state =
  State.add_preconditions
    [(bvlt 64 (cb 64 0) num_blocks);
     (bveq 7 (bv_partsel num_blocks 57 7) bv_zero);]
    state;;
