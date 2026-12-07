module
public import Rind.Aarch64.ChaCha20Poly1305Ad
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm Rind.AArch64.ChaCha20Poly1305

/-!
# rind's aarch64 ChaCha20-Poly1305 programs in named blocks

`sealNamed` and `openNamed` are `sealProg` and `openProg`
(`RindIsa/AArch64/ChaCha20Poly1305.lean`) with their repeated parts named,
and `sealProg_eq` and `openProg_eq` check they are the same programs by
`rfl`, so a proof about the named ones is one about the flat ones that
`admin/prove lean` checks byte for byte. The names:

* `polyMul`, `polyAdd`, `polyBlock` (`ChaCha20Poly1305Poly`,
  `ChaCha20Poly1305Ad`): Poly1305's multiply-and-reduce, its block
  addition, and a block loaded from `x3` and hashed, all 31 copies of the
  multiply in the two programs;
* `adBlocks` and `adTail` (`ChaCha20Poly1305Ad`): the inlined AAD hash, in
  each program's two paths;
* `doubleRound1`, `doubleRound2`, and `doubleRound3`: ChaCha20's double
  round over one, two, or three blocks, in the NEON registers aws-lc
  gives them;
* `setup128` and `final128`: the short paths' three blocks before and after
  their rounds, and `finalInit` and `finalMain`, seal's first five and each
  main-loop five after theirs;
* `roundA` and `roundB`: the two halves of the double round over five
  blocks, four in vertical lanes and one in rows, which the initial rounds
  run back to back and the main loops' rounds with Poly1305 blocks
  between them;
* `sealTail` and `openTail`: what each program runs after its main paths,
  the blocks and partial block left, then `finish`, the same last block in
  both: the lengths block hashed, the tag stored, and the frame loaded.
-/

namespace rind.aarch64.chacha20poly1305asm

/-- ChaCha20's double round over one block: `v0`, `v5`, `v10`, `v15`. -/
def doubleRound1 : List Ins :=
  [vop (.add .s4 .v0 .v0 .v5),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.rev .rev32h .v15 .v15),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.logic .eor .v5 .v5 .v10),
   vop (.shift .ushr .s4 .v20 .v5 20),
   vop (.shift .sli .s4 .v20 .v5 12),
   vop (.add .s4 .v0 .v0 .v20),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.tbl .v15 .v15 .v26),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.logic .eor .v20 .v20 .v10),
   vop (.shift .ushr .s4 .v5 .v20 25),
   vop (.shift .sli .s4 .v5 .v20 7),
   vop (.ext .v5 .v5 .v5 4),
   vop (.ext .v10 .v10 .v10 8),
   vop (.ext .v15 .v15 .v15 12),
   vop (.add .s4 .v0 .v0 .v5),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.rev .rev32h .v15 .v15),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.logic .eor .v5 .v5 .v10),
   vop (.shift .ushr .s4 .v20 .v5 20),
   vop (.shift .sli .s4 .v20 .v5 12),
   vop (.add .s4 .v0 .v0 .v20),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.tbl .v15 .v15 .v26),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.logic .eor .v20 .v20 .v10),
   vop (.shift .ushr .s4 .v5 .v20 25),
   vop (.shift .sli .s4 .v5 .v20 7),
   vop (.ext .v5 .v5 .v5 12),
   vop (.ext .v10 .v10 .v10 8),
   vop (.ext .v15 .v15 .v15 4)]

/-- ChaCha20's double round over two blocks. -/
def doubleRound2 : List Ins :=
  [vop (.add .s4 .v0 .v0 .v5),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.rev .rev32h .v15 .v15),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.logic .eor .v5 .v5 .v10),
   vop (.shift .ushr .s4 .v20 .v5 20),
   vop (.shift .sli .s4 .v20 .v5 12),
   vop (.add .s4 .v0 .v0 .v20),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.tbl .v15 .v15 .v26),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.logic .eor .v20 .v20 .v10),
   vop (.shift .ushr .s4 .v5 .v20 25),
   vop (.shift .sli .s4 .v5 .v20 7),
   vop (.ext .v5 .v5 .v5 4),
   vop (.ext .v10 .v10 .v10 8),
   vop (.ext .v15 .v15 .v15 12),
   vop (.add .s4 .v1 .v1 .v6),
   vop (.logic .eor .v16 .v16 .v1),
   vop (.rev .rev32h .v16 .v16),
   vop (.add .s4 .v11 .v11 .v16),
   vop (.logic .eor .v6 .v6 .v11),
   vop (.shift .ushr .s4 .v20 .v6 20),
   vop (.shift .sli .s4 .v20 .v6 12),
   vop (.add .s4 .v1 .v1 .v20),
   vop (.logic .eor .v16 .v16 .v1),
   vop (.tbl .v16 .v16 .v26),
   vop (.add .s4 .v11 .v11 .v16),
   vop (.logic .eor .v20 .v20 .v11),
   vop (.shift .ushr .s4 .v6 .v20 25),
   vop (.shift .sli .s4 .v6 .v20 7),
   vop (.ext .v6 .v6 .v6 4),
   vop (.ext .v11 .v11 .v11 8),
   vop (.ext .v16 .v16 .v16 12),
   vop (.add .s4 .v0 .v0 .v5),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.rev .rev32h .v15 .v15),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.logic .eor .v5 .v5 .v10),
   vop (.shift .ushr .s4 .v20 .v5 20),
   vop (.shift .sli .s4 .v20 .v5 12),
   vop (.add .s4 .v0 .v0 .v20),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.tbl .v15 .v15 .v26),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.logic .eor .v20 .v20 .v10),
   vop (.shift .ushr .s4 .v5 .v20 25),
   vop (.shift .sli .s4 .v5 .v20 7),
   vop (.ext .v5 .v5 .v5 12),
   vop (.ext .v10 .v10 .v10 8),
   vop (.ext .v15 .v15 .v15 4),
   vop (.add .s4 .v1 .v1 .v6),
   vop (.logic .eor .v16 .v16 .v1),
   vop (.rev .rev32h .v16 .v16),
   vop (.add .s4 .v11 .v11 .v16),
   vop (.logic .eor .v6 .v6 .v11),
   vop (.shift .ushr .s4 .v20 .v6 20),
   vop (.shift .sli .s4 .v20 .v6 12),
   vop (.add .s4 .v1 .v1 .v20),
   vop (.logic .eor .v16 .v16 .v1),
   vop (.tbl .v16 .v16 .v26),
   vop (.add .s4 .v11 .v11 .v16),
   vop (.logic .eor .v20 .v20 .v11),
   vop (.shift .ushr .s4 .v6 .v20 25),
   vop (.shift .sli .s4 .v6 .v20 7),
   vop (.ext .v6 .v6 .v6 12),
   vop (.ext .v11 .v11 .v11 8),
   vop (.ext .v16 .v16 .v16 4)]

/-- ChaCha20's double round over three blocks. -/
def doubleRound3 : List Ins :=
  [vop (.add .s4 .v0 .v0 .v5),
   vop (.add .s4 .v1 .v1 .v6),
   vop (.add .s4 .v2 .v2 .v7),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.logic .eor .v16 .v16 .v1),
   vop (.logic .eor .v17 .v17 .v2),
   vop (.rev .rev32h .v15 .v15),
   vop (.rev .rev32h .v16 .v16),
   vop (.rev .rev32h .v17 .v17),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.add .s4 .v11 .v11 .v16),
   vop (.add .s4 .v12 .v12 .v17),
   vop (.logic .eor .v5 .v5 .v10),
   vop (.logic .eor .v6 .v6 .v11),
   vop (.logic .eor .v7 .v7 .v12),
   vop (.shift .ushr .s4 .v20 .v5 20),
   vop (.shift .sli .s4 .v20 .v5 12),
   vop (.shift .ushr .s4 .v5 .v6 20),
   vop (.shift .sli .s4 .v5 .v6 12),
   vop (.shift .ushr .s4 .v6 .v7 20),
   vop (.shift .sli .s4 .v6 .v7 12),
   vop (.add .s4 .v0 .v0 .v20),
   vop (.add .s4 .v1 .v1 .v5),
   vop (.add .s4 .v2 .v2 .v6),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.logic .eor .v16 .v16 .v1),
   vop (.logic .eor .v17 .v17 .v2),
   vop (.tbl .v15 .v15 .v26),
   vop (.tbl .v16 .v16 .v26),
   vop (.tbl .v17 .v17 .v26),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.add .s4 .v11 .v11 .v16),
   vop (.add .s4 .v12 .v12 .v17),
   vop (.logic .eor .v20 .v20 .v10),
   vop (.logic .eor .v5 .v5 .v11),
   vop (.logic .eor .v6 .v6 .v12),
   vop (.shift .ushr .s4 .v7 .v6 25),
   vop (.shift .sli .s4 .v7 .v6 7),
   vop (.shift .ushr .s4 .v6 .v5 25),
   vop (.shift .sli .s4 .v6 .v5 7),
   vop (.shift .ushr .s4 .v5 .v20 25),
   vop (.shift .sli .s4 .v5 .v20 7),
   vop (.ext .v5 .v5 .v5 4),
   vop (.ext .v6 .v6 .v6 4),
   vop (.ext .v7 .v7 .v7 4),
   vop (.ext .v10 .v10 .v10 8),
   vop (.ext .v11 .v11 .v11 8),
   vop (.ext .v12 .v12 .v12 8),
   vop (.ext .v15 .v15 .v15 12),
   vop (.ext .v16 .v16 .v16 12),
   vop (.ext .v17 .v17 .v17 12),
   vop (.add .s4 .v0 .v0 .v5),
   vop (.add .s4 .v1 .v1 .v6),
   vop (.add .s4 .v2 .v2 .v7),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.logic .eor .v16 .v16 .v1),
   vop (.logic .eor .v17 .v17 .v2),
   vop (.rev .rev32h .v15 .v15),
   vop (.rev .rev32h .v16 .v16),
   vop (.rev .rev32h .v17 .v17),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.add .s4 .v11 .v11 .v16),
   vop (.add .s4 .v12 .v12 .v17),
   vop (.logic .eor .v5 .v5 .v10),
   vop (.logic .eor .v6 .v6 .v11),
   vop (.logic .eor .v7 .v7 .v12),
   vop (.shift .ushr .s4 .v20 .v5 20),
   vop (.shift .sli .s4 .v20 .v5 12),
   vop (.shift .ushr .s4 .v5 .v6 20),
   vop (.shift .sli .s4 .v5 .v6 12),
   vop (.shift .ushr .s4 .v6 .v7 20),
   vop (.shift .sli .s4 .v6 .v7 12),
   vop (.add .s4 .v0 .v0 .v20),
   vop (.add .s4 .v1 .v1 .v5),
   vop (.add .s4 .v2 .v2 .v6),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.logic .eor .v16 .v16 .v1),
   vop (.logic .eor .v17 .v17 .v2),
   vop (.tbl .v15 .v15 .v26),
   vop (.tbl .v16 .v16 .v26),
   vop (.tbl .v17 .v17 .v26),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.add .s4 .v11 .v11 .v16),
   vop (.add .s4 .v12 .v12 .v17),
   vop (.logic .eor .v20 .v20 .v10),
   vop (.logic .eor .v5 .v5 .v11),
   vop (.logic .eor .v6 .v6 .v12),
   vop (.shift .ushr .s4 .v7 .v6 25),
   vop (.shift .sli .s4 .v7 .v6 7),
   vop (.shift .ushr .s4 .v6 .v5 25),
   vop (.shift .sli .s4 .v6 .v5 7),
   vop (.shift .ushr .s4 .v5 .v20 25),
   vop (.shift .sli .s4 .v5 .v20 7),
   vop (.ext .v5 .v5 .v5 12),
   vop (.ext .v6 .v6 .v6 12),
   vop (.ext .v7 .v7 .v7 12),
   vop (.ext .v10 .v10 .v10 8),
   vop (.ext .v11 .v11 .v11 8),
   vop (.ext .v12 .v12 .v12 8),
   vop (.ext .v15 .v15 .v15 4),
   vop (.ext .v16 .v16 .v16 4),
   vop (.ext .v17 .v17 .v17 4)]

/-- The column half of ChaCha20's double round over five blocks: four in vertical lanes, word `i` of block `l` in lane `l` of `v<5 (i / 4) + i % 4>`, and a fifth in `v4`, `v9`, `v14`, and `v19`, whose rows it then turns to the diagonals. -/
def roundA : List Ins :=
  [vop (.add .s4 .v0 .v0 .v5),
   vop (.add .s4 .v1 .v1 .v6),
   vop (.add .s4 .v2 .v2 .v7),
   vop (.add .s4 .v3 .v3 .v8),
   vop (.add .s4 .v4 .v4 .v9),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.logic .eor .v16 .v16 .v1),
   vop (.logic .eor .v17 .v17 .v2),
   vop (.logic .eor .v18 .v18 .v3),
   vop (.logic .eor .v19 .v19 .v4),
   vop (.rev .rev32h .v15 .v15),
   vop (.rev .rev32h .v16 .v16),
   vop (.rev .rev32h .v17 .v17),
   vop (.rev .rev32h .v18 .v18),
   vop (.rev .rev32h .v19 .v19),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.add .s4 .v11 .v11 .v16),
   vop (.add .s4 .v12 .v12 .v17),
   vop (.add .s4 .v13 .v13 .v18),
   vop (.add .s4 .v14 .v14 .v19),
   vop (.logic .eor .v5 .v5 .v10),
   vop (.logic .eor .v6 .v6 .v11),
   vop (.logic .eor .v7 .v7 .v12),
   vop (.logic .eor .v8 .v8 .v13),
   vop (.logic .eor .v9 .v9 .v14),
   vop (.shift .ushr .s4 .v20 .v5 20),
   vop (.shift .sli .s4 .v20 .v5 12),
   vop (.shift .ushr .s4 .v5 .v6 20),
   vop (.shift .sli .s4 .v5 .v6 12),
   vop (.shift .ushr .s4 .v6 .v7 20),
   vop (.shift .sli .s4 .v6 .v7 12),
   vop (.shift .ushr .s4 .v7 .v8 20),
   vop (.shift .sli .s4 .v7 .v8 12),
   vop (.shift .ushr .s4 .v8 .v9 20),
   vop (.shift .sli .s4 .v8 .v9 12),
   vop (.add .s4 .v0 .v0 .v20),
   vop (.add .s4 .v1 .v1 .v5),
   vop (.add .s4 .v2 .v2 .v6),
   vop (.add .s4 .v3 .v3 .v7),
   vop (.add .s4 .v4 .v4 .v8),
   vop (.logic .eor .v15 .v15 .v0),
   vop (.logic .eor .v16 .v16 .v1),
   vop (.logic .eor .v17 .v17 .v2),
   vop (.logic .eor .v18 .v18 .v3),
   vop (.logic .eor .v19 .v19 .v4),
   vop (.tbl .v15 .v15 .v26),
   vop (.tbl .v16 .v16 .v26),
   vop (.tbl .v17 .v17 .v26),
   vop (.tbl .v18 .v18 .v26),
   vop (.tbl .v19 .v19 .v26),
   vop (.add .s4 .v10 .v10 .v15),
   vop (.add .s4 .v11 .v11 .v16),
   vop (.add .s4 .v12 .v12 .v17),
   vop (.add .s4 .v13 .v13 .v18),
   vop (.add .s4 .v14 .v14 .v19),
   vop (.logic .eor .v20 .v20 .v10),
   vop (.logic .eor .v5 .v5 .v11),
   vop (.logic .eor .v6 .v6 .v12),
   vop (.logic .eor .v7 .v7 .v13),
   vop (.logic .eor .v8 .v8 .v14),
   vop (.shift .ushr .s4 .v9 .v8 25),
   vop (.shift .sli .s4 .v9 .v8 7),
   vop (.shift .ushr .s4 .v8 .v7 25),
   vop (.shift .sli .s4 .v8 .v7 7),
   vop (.shift .ushr .s4 .v7 .v6 25),
   vop (.shift .sli .s4 .v7 .v6 7),
   vop (.shift .ushr .s4 .v6 .v5 25),
   vop (.shift .sli .s4 .v6 .v5 7),
   vop (.shift .ushr .s4 .v5 .v20 25),
   vop (.shift .sli .s4 .v5 .v20 7),
   vop (.ext .v9 .v9 .v9 4),
   vop (.ext .v14 .v14 .v14 8),
   vop (.ext .v19 .v19 .v19 12)]

/-- The diagonal half, which turns the fifth block's rows back. -/
def roundB : List Ins :=
  [vop (.add .s4 .v0 .v0 .v6),
   vop (.add .s4 .v1 .v1 .v7),
   vop (.add .s4 .v2 .v2 .v8),
   vop (.add .s4 .v3 .v3 .v5),
   vop (.add .s4 .v4 .v4 .v9),
   vop (.logic .eor .v18 .v18 .v0),
   vop (.logic .eor .v15 .v15 .v1),
   vop (.logic .eor .v16 .v16 .v2),
   vop (.logic .eor .v17 .v17 .v3),
   vop (.logic .eor .v19 .v19 .v4),
   vop (.rev .rev32h .v18 .v18),
   vop (.rev .rev32h .v15 .v15),
   vop (.rev .rev32h .v16 .v16),
   vop (.rev .rev32h .v17 .v17),
   vop (.rev .rev32h .v19 .v19),
   vop (.add .s4 .v12 .v12 .v18),
   vop (.add .s4 .v13 .v13 .v15),
   vop (.add .s4 .v10 .v10 .v16),
   vop (.add .s4 .v11 .v11 .v17),
   vop (.add .s4 .v14 .v14 .v19),
   vop (.logic .eor .v6 .v6 .v12),
   vop (.logic .eor .v7 .v7 .v13),
   vop (.logic .eor .v8 .v8 .v10),
   vop (.logic .eor .v5 .v5 .v11),
   vop (.logic .eor .v9 .v9 .v14),
   vop (.shift .ushr .s4 .v20 .v6 20),
   vop (.shift .sli .s4 .v20 .v6 12),
   vop (.shift .ushr .s4 .v6 .v7 20),
   vop (.shift .sli .s4 .v6 .v7 12),
   vop (.shift .ushr .s4 .v7 .v8 20),
   vop (.shift .sli .s4 .v7 .v8 12),
   vop (.shift .ushr .s4 .v8 .v5 20),
   vop (.shift .sli .s4 .v8 .v5 12),
   vop (.shift .ushr .s4 .v5 .v9 20),
   vop (.shift .sli .s4 .v5 .v9 12),
   vop (.add .s4 .v0 .v0 .v20),
   vop (.add .s4 .v1 .v1 .v6),
   vop (.add .s4 .v2 .v2 .v7),
   vop (.add .s4 .v3 .v3 .v8),
   vop (.add .s4 .v4 .v4 .v5),
   vop (.logic .eor .v18 .v18 .v0),
   vop (.logic .eor .v15 .v15 .v1),
   vop (.logic .eor .v16 .v16 .v2),
   vop (.logic .eor .v17 .v17 .v3),
   vop (.logic .eor .v19 .v19 .v4),
   vop (.tbl .v18 .v18 .v26),
   vop (.tbl .v15 .v15 .v26),
   vop (.tbl .v16 .v16 .v26),
   vop (.tbl .v17 .v17 .v26),
   vop (.tbl .v19 .v19 .v26),
   vop (.add .s4 .v12 .v12 .v18),
   vop (.add .s4 .v13 .v13 .v15),
   vop (.add .s4 .v10 .v10 .v16),
   vop (.add .s4 .v11 .v11 .v17),
   vop (.add .s4 .v14 .v14 .v19),
   vop (.logic .eor .v20 .v20 .v12),
   vop (.logic .eor .v6 .v6 .v13),
   vop (.logic .eor .v7 .v7 .v10),
   vop (.logic .eor .v8 .v8 .v11),
   vop (.logic .eor .v5 .v5 .v14),
   vop (.shift .ushr .s4 .v9 .v5 25),
   vop (.shift .sli .s4 .v9 .v5 7),
   vop (.shift .ushr .s4 .v5 .v8 25),
   vop (.shift .sli .s4 .v5 .v8 7),
   vop (.shift .ushr .s4 .v8 .v7 25),
   vop (.shift .sli .s4 .v8 .v7 7),
   vop (.shift .ushr .s4 .v7 .v6 25),
   vop (.shift .sli .s4 .v7 .v6 7),
   vop (.shift .ushr .s4 .v6 .v20 25),
   vop (.shift .sli .s4 .v6 .v20 7),
   vop (.ext .v9 .v9 .v9 12),
   vop (.ext .v14 .v14 .v14 8),
   vop (.ext .v19 .v19 .v19 4)]

/-- The short paths' three blocks, from the constants in `v24` and the key, counter, and nonce rows in `v28` to `v30`: the next two counters in `v<i>`, `v<5 + i>`, `v<10 + i>`, `v<15 + i>` for `i` 0 and 1, and the counter itself, Poly1305's key, for `i` 2. -/
def setup128 : List Ins :=
  [vop (.logic .eor .v25 .v25 .v25),
   .vg (.movz .x .x11 1 0),
   vop (.ins .s4 .v25 0 .x11),
   vop (.mov .v0 .v24),
   vop (.mov .v1 .v24),
   vop (.mov .v2 .v24),
   vop (.mov .v5 .v28),
   vop (.mov .v6 .v28),
   vop (.mov .v7 .v28),
   vop (.mov .v10 .v29),
   vop (.mov .v11 .v29),
   vop (.mov .v12 .v29),
   vop (.mov .v17 .v30),
   vop (.add .s4 .v15 .v17 .v25),
   vop (.add .s4 .v16 .v15 .v25),
   .vg (.movz .x .x6 10 0)]

/-- The short paths' blocks with their states added back: the two key-stream blocks, and Poly1305's `r`, clamped, in `x16` and `x17`, and its `s` in `v27`. -/
def final128 : List Ins :=
  [vop (.add .s4 .v0 .v0 .v24),
   vop (.add .s4 .v1 .v1 .v24),
   vop (.add .s4 .v2 .v2 .v24),
   vop (.add .s4 .v5 .v5 .v28),
   vop (.add .s4 .v6 .v6 .v28),
   vop (.add .s4 .v7 .v7 .v28),
   vop (.add .s4 .v10 .v10 .v29),
   vop (.add .s4 .v11 .v11 .v29),
   vop (.add .s4 .v30 .v30 .v25),
   vop (.add .s4 .v15 .v15 .v30),
   vop (.add .s4 .v30 .v30 .v25),
   vop (.add .s4 .v16 .v16 .v30),
   vop (.logic .and .v2 .v2 .v27),
   .vg (.umov .x .x16 .v2 0),
   .vg (.umov .x .x17 .v2 1),
   vop (.mov .v27 .v7),
   .cmpImm .x4 16]

/-- Seal's first five blocks with their states added back: the four vertical blocks' key streams turned to rows, `v<i>`, `v<5 + i>`, `v<10 + i>`, `v<15 + i>` for block `i`, and Poly1305's `r`, clamped, in `x16` and `x17`, and its `s` in `v27`, from the fifth. -/
def finalInit : List Ins :=
  [vop (.add .s4 .v15 .v15 .v25),
   .vg (.movz .x .x11 4 0),
   vop (.dup .s4 .v20 .x11),
   vop (.add .s4 .v25 .v25 .v20),
   vop (.perm .zip1 .s4 .v20 .v0 .v1),
   vop (.perm .zip2 .s4 .v21 .v0 .v1),
   vop (.perm .zip1 .s4 .v22 .v2 .v3),
   vop (.perm .zip2 .s4 .v23 .v2 .v3),
   vop (.perm .zip1 .d2 .v0 .v20 .v22),
   vop (.perm .zip2 .d2 .v1 .v20 .v22),
   vop (.perm .zip1 .d2 .v2 .v21 .v23),
   vop (.perm .zip2 .d2 .v3 .v21 .v23),
   vop (.perm .zip1 .s4 .v20 .v5 .v6),
   vop (.perm .zip2 .s4 .v21 .v5 .v6),
   vop (.perm .zip1 .s4 .v22 .v7 .v8),
   vop (.perm .zip2 .s4 .v23 .v7 .v8),
   vop (.perm .zip1 .d2 .v5 .v20 .v22),
   vop (.perm .zip2 .d2 .v6 .v20 .v22),
   vop (.perm .zip1 .d2 .v7 .v21 .v23),
   vop (.perm .zip2 .d2 .v8 .v21 .v23),
   vop (.perm .zip1 .s4 .v20 .v10 .v11),
   vop (.perm .zip2 .s4 .v21 .v10 .v11),
   vop (.perm .zip1 .s4 .v22 .v12 .v13),
   vop (.perm .zip2 .s4 .v23 .v12 .v13),
   vop (.perm .zip1 .d2 .v10 .v20 .v22),
   vop (.perm .zip2 .d2 .v11 .v20 .v22),
   vop (.perm .zip1 .d2 .v12 .v21 .v23),
   vop (.perm .zip2 .d2 .v13 .v21 .v23),
   vop (.perm .zip1 .s4 .v20 .v15 .v16),
   vop (.perm .zip2 .s4 .v21 .v15 .v16),
   vop (.perm .zip1 .s4 .v22 .v17 .v18),
   vop (.perm .zip2 .s4 .v23 .v17 .v18),
   vop (.perm .zip1 .d2 .v15 .v20 .v22),
   vop (.perm .zip2 .d2 .v16 .v20 .v22),
   vop (.perm .zip1 .d2 .v17 .v21 .v23),
   vop (.perm .zip2 .d2 .v18 .v21 .v23),
   vop (.add .s4 .v4 .v4 .v24),
   vop (.add .s4 .v9 .v9 .v28),
   vop (.logic .and .v4 .v4 .v27),
   vop (.add .s4 .v0 .v0 .v24),
   vop (.add .s4 .v5 .v5 .v28),
   vop (.add .s4 .v10 .v10 .v29),
   vop (.add .s4 .v15 .v15 .v30),
   vop (.add .s4 .v1 .v1 .v24),
   vop (.add .s4 .v6 .v6 .v28),
   vop (.add .s4 .v11 .v11 .v29),
   vop (.add .s4 .v16 .v16 .v30),
   vop (.add .s4 .v2 .v2 .v24),
   vop (.add .s4 .v7 .v7 .v28),
   vop (.add .s4 .v12 .v12 .v29),
   vop (.add .s4 .v17 .v17 .v30),
   vop (.add .s4 .v3 .v3 .v24),
   vop (.add .s4 .v8 .v8 .v28),
   vop (.add .s4 .v13 .v13 .v29),
   vop (.add .s4 .v18 .v18 .v30),
   .vg (.umov .x .x16 .v4 0),
   .vg (.umov .x .x17 .v4 1),
   vop (.mov .v27 .v9),
   .cmpImm .x4 16]

/-- Seal's main loop's five blocks with their states added back: the four vertical blocks' key streams turned to rows and the fifth's, each block `i` in `v<i>`, `v<5 + i>`, `v<10 + i>`, `v<15 + i>`, and the counters in `v25` moved on five. -/
def finalMain : List Ins :=
  [vop (.logic .eor .v20 .v20 .v20),
   vop (.not .v21 .v20),
   vop (.sub .s4 .v21 .v25 .v21),
   vop (.ext .v20 .v21 .v20 12),
   vop (.add .s4 .v19 .v19 .v20),
   vop (.add .s4 .v15 .v15 .v25),
   .vg (.movz .x .x11 5 0),
   vop (.dup .s4 .v20 .x11),
   vop (.add .s4 .v25 .v25 .v20),
   vop (.perm .zip1 .s4 .v20 .v0 .v1),
   vop (.perm .zip2 .s4 .v21 .v0 .v1),
   vop (.perm .zip1 .s4 .v22 .v2 .v3),
   vop (.perm .zip2 .s4 .v23 .v2 .v3),
   vop (.perm .zip1 .d2 .v0 .v20 .v22),
   vop (.perm .zip2 .d2 .v1 .v20 .v22),
   vop (.perm .zip1 .d2 .v2 .v21 .v23),
   vop (.perm .zip2 .d2 .v3 .v21 .v23),
   vop (.perm .zip1 .s4 .v20 .v5 .v6),
   vop (.perm .zip2 .s4 .v21 .v5 .v6),
   vop (.perm .zip1 .s4 .v22 .v7 .v8),
   vop (.perm .zip2 .s4 .v23 .v7 .v8),
   vop (.perm .zip1 .d2 .v5 .v20 .v22),
   vop (.perm .zip2 .d2 .v6 .v20 .v22),
   vop (.perm .zip1 .d2 .v7 .v21 .v23),
   vop (.perm .zip2 .d2 .v8 .v21 .v23),
   vop (.perm .zip1 .s4 .v20 .v10 .v11),
   vop (.perm .zip2 .s4 .v21 .v10 .v11),
   vop (.perm .zip1 .s4 .v22 .v12 .v13),
   vop (.perm .zip2 .s4 .v23 .v12 .v13),
   vop (.perm .zip1 .d2 .v10 .v20 .v22),
   vop (.perm .zip2 .d2 .v11 .v20 .v22),
   vop (.perm .zip1 .d2 .v12 .v21 .v23),
   vop (.perm .zip2 .d2 .v13 .v21 .v23),
   vop (.perm .zip1 .s4 .v20 .v15 .v16),
   vop (.perm .zip2 .s4 .v21 .v15 .v16),
   vop (.perm .zip1 .s4 .v22 .v17 .v18),
   vop (.perm .zip2 .s4 .v23 .v17 .v18),
   vop (.perm .zip1 .d2 .v15 .v20 .v22),
   vop (.perm .zip2 .d2 .v16 .v20 .v22),
   vop (.perm .zip1 .d2 .v17 .v21 .v23),
   vop (.perm .zip2 .d2 .v18 .v21 .v23),
   vop (.add .s4 .v0 .v0 .v24),
   vop (.add .s4 .v5 .v5 .v28),
   vop (.add .s4 .v10 .v10 .v29),
   vop (.add .s4 .v15 .v15 .v30),
   vop (.add .s4 .v1 .v1 .v24),
   vop (.add .s4 .v6 .v6 .v28),
   vop (.add .s4 .v11 .v11 .v29),
   vop (.add .s4 .v16 .v16 .v30),
   vop (.add .s4 .v2 .v2 .v24),
   vop (.add .s4 .v7 .v7 .v28),
   vop (.add .s4 .v12 .v12 .v29),
   vop (.add .s4 .v17 .v17 .v30),
   vop (.add .s4 .v3 .v3 .v24),
   vop (.add .s4 .v8 .v8 .v28),
   vop (.add .s4 .v13 .v13 .v29),
   vop (.add .s4 .v18 .v18 .v30),
   vop (.add .s4 .v4 .v4 .v24),
   vop (.add .s4 .v9 .v9 .v28),
   vop (.add .s4 .v14 .v14 .v29),
   vop (.add .s4 .v19 .v19 .v30),
   .cmpImm .x2 320]

/-- Both programs' last block: the lengths block hashed, the accumulator reduced modulo `p`, `s` added, the tag stored at `x5`, and `d8` to `d15` and the stack pointer restored. -/
def finish : List Ins :=
  [.vg (.umov .x .x11 .v31 0),
   .vg (.umov .x .x12 .v31 1)] ++
  polyAdd ++ polyMul ++
  [.neg .x12 .x15,
   .vg (.movz .x .x13 3 0),
   .addsImm .x11 .x8 5,
   .vg (.sbcs .x .x12 .x9 .x12),
   .vg (.sbcs .x .x13 .x10 .x13),
   .vg (.csel .x .x8 .x11 .x8),
   .vg (.csel .x .x9 .x12 .x9),
   .vg (.csel .x .x10 .x13 .x10),
   .vg (.umov .x .x11 .v27 0),
   .vg (.umov .x .x12 .v27 1),
   .vg (.adds .x .x8 .x8 .x11),
   .vg (.adcs .x .x9 .x9 .x12),
   .vg (.adc .x .x10 .x10 .x15),
   .vg (.stp .x8 .x9 .x5 0),
   .ldpD .v10 .v11 16,
   .ldpD .v12 .v13 32,
   .ldpD .v14 .v15 48,
   .ldpDPost .v8 .v9 64]

/-- Seal's 64 bytes: four 16-byte blocks loaded from `x1`, each XORed with its row of the key stream in `v0`, `v5`, `v10`, and `v15`, hashed, and stored at `x0`, then the next blocks' key streams moved down. -/
def sealTail64 : List Ins :=
  [.ld1 4 .b16 .v20 .x1 true,
   vop (.logic .eor .v20 .v20 .v0),
   vop (.logic .eor .v21 .v21 .v5),
   vop (.logic .eor .v22 .v22 .v10),
   vop (.logic .eor .v23 .v23 .v15),
   .vg (.umov .x .x11 .v20 0),
   .vg (.umov .x .x12 .v20 1)] ++
  polyAdd ++ polyMul ++
  [.vg (.umov .x .x11 .v21 0),
   .vg (.umov .x .x12 .v21 1)] ++
  polyAdd ++ polyMul ++
  [.vg (.umov .x .x11 .v22 0),
   .vg (.umov .x .x12 .v22 1)] ++
  polyAdd ++ polyMul ++
  [.vg (.umov .x .x11 .v23 0),
   .vg (.umov .x .x12 .v23 1)] ++
  polyAdd ++ polyMul ++
  [.st1 4 .b16 .v20 .x0 true,
   .vg (.subImm .x .x2 .x2 64),
   vop (.mov .v0 .v1),
   vop (.mov .v5 .v6),
   vop (.mov .v10 .v11),
   vop (.mov .v15 .v16),
   vop (.mov .v1 .v2),
   vop (.mov .v6 .v7),
   vop (.mov .v11 .v12),
   vop (.mov .v16 .v17),
   vop (.mov .v2 .v3),
   vop (.mov .v7 .v8),
   vop (.mov .v12 .v13),
   vop (.mov .v17 .v18),
   vop (.mov .v3 .v4),
   vop (.mov .v8 .v9),
   vop (.mov .v13 .v14),
   vop (.mov .v18 .v19),
   .cmpImm .x2 64]

/-- Seal's 16 bytes: a block loaded from `x1`, XORed with the key stream in `v0`, hashed, and stored at `x0`, then the next rows moved down. -/
def sealTail16 : List Ins :=
  [.ld1 1 .b16 .v20 .x1 true,
   vop (.logic .eor .v20 .v20 .v0),
   .vg (.umov .x .x11 .v20 0),
   .vg (.umov .x .x12 .v20 1)] ++
  polyAdd ++ polyMul ++
  [.st1 1 .b16 .v20 .x0 true,
   .vg (.subImm .x .x2 .x2 16),
   vop (.mov .v0 .v5),
   vop (.mov .v5 .v10),
   vop (.mov .v10 .v15),
   .cmpImm .x2 16]

/-- Seal's partial block: clear `v20` and `v21`, set `v22`, count the bytes in `x6`, and point `x1` past them. -/
def sealPartialInit : List Ins :=
  [vop (.logic .eor .v20 .v20 .v20),
   vop (.logic .eor .v21 .v21 .v21),
   vop (.not .v22 .v20),
   .movReg .x6 .x2,
   .vg (.add .x .x1 .x1 .x2)]

/-- The byte before `x1` shifted in below `v20`, and a byte of ones below `v21`. -/
def sealCompose : List Ins :=
  [vop (.ext .v20 .v20 .v20 15),
   .ldrbPreDec .x11 .x1,
   vop (.ins .b16 .v20 0 .x11),
   vop (.ext .v21 .v22 .v21 15),
   .subsImm .x2 .x2 1]

/-- The partial block XORed with the key stream masked to its length, kept in `v21` to hash. -/
def sealMix : List Ins :=
  [vop (.logic .and .v0 .v0 .v21),
   vop (.logic .eor .v20 .v20 .v0),
   vop (.mov .v21 .v20)]

/-- `v20`'s low byte stored at `x0`, and `v20` shifted a byte down. -/
def tailStore : List Ins :=
  [.umovB .x11 .v20 0,
   .strbPostInc .x11 .x0,
   vop (.ext .v20 .v20 .v20 1),
   .subsImm .x6 .x6 1]

/-- The partial block of ciphertext in `v21` hashed. -/
def sealPartialHash : List Ins :=
  [.vg (.umov .x .x11 .v21 0),
   .vg (.umov .x .x12 .v21 1)] ++
  polyAdd ++ polyMul

/-- Seal's tail: the 64- and 16-byte blocks left, the partial block, and `finish`. -/
def sealTail : Prog I :=
  (seqs
    [(.block
       [.cmpImm .x2 64]),
     (.ite (.flags .lt) -- seal_tail_64
       (.block [])
       (.loop -- seal_tail_64_loop
         (.block sealTail64)
         (.flags .ge))),
     (.block
       [.cmpImm .x2 16]),
     (.ite (.flags .lt) -- seal_tail_16
       (.block [])
       (.loop -- seal_tail_16_loop
         (.block sealTail16)
         (.flags .ge))),
     (.ite (.vg (.zero .x .x2)) -- seal_tail_partial
       (.block [])
       (seqs
         [(.block sealPartialInit),
          (.loop -- seal_tail_compose
            (.block sealCompose)
            (.flags .gt)),
          (.block sealMix),
          (.loop -- seal_tail_store
            (.block tailStore)
            (.flags .gt)),
          (.block sealPartialHash)])),
     (.block finish)])

/-- Open's 16 bytes: a block loaded from `x1`, XORed with the key stream in `v0`, and stored at `x0`, then the next rows moved down. -/
def openTail16 : List Ins :=
  [.ld1 1 .b16 .v20 .x1 true,
   vop (.logic .eor .v20 .v20 .v0),
   .st1 1 .b16 .v20 .x0 true,
   vop (.mov .v0 .v5),
   vop (.mov .v5 .v10),
   vop (.mov .v10 .v15),
   .vg (.subImm .x .x2 .x2 16),
   .cmpImm .x2 16]

/-- Open's partial block: clear `v20` and `v21`, set `v22`, point `x7` past the bytes, and count them in `x6`. -/
def openPartialInit : List Ins :=
  [vop (.logic .eor .v20 .v20 .v20),
   vop (.logic .eor .v21 .v21 .v21),
   vop (.not .v22 .v20),
   .vg (.add .x .x7 .x1 .x2),
   .movReg .x6 .x2]

/-- The byte before `x7` shifted in below `v20`, and a byte of ones below `v21`. -/
def openCompose : List Ins :=
  [vop (.ext .v20 .v20 .v20 15),
   .ldrbPreDec .x11 .x7,
   vop (.ins .b16 .v20 0 .x11),
   vop (.ext .v21 .v22 .v21 15),
   .subsImm .x2 .x2 1]

/-- The partial block of ciphertext, masked to its length, hashed, then XORed with the key stream. -/
def openMix : List Ins :=
  [vop (.logic .and .v20 .v20 .v21),
   .vg (.umov .x .x11 .v20 0),
   .vg (.umov .x .x12 .v20 1)] ++
  polyAdd ++ polyMul ++
  [vop (.logic .eor .v20 .v20 .v0)]

/-- Open's tail: the 16-byte blocks left, the partial block, and `finish`. -/
def openTail : Prog I :=
  (seqs
    [(.block
       [.cmpImm .x2 16]),
     (.ite (.flags .lt) -- open_tail_16
       (.block [])
       (.loop -- open_tail_16_loop
         (.block openTail16)
         (.flags .ge))),
     (.ite (.vg (.zero .x .x2)) -- open_tail_partial
       (.block [])
       (seqs
         [(.block openPartialInit),
          (.loop -- open_tail_compose
            (.block openCompose)
            (.flags .gt)),
          (.block openMix),
          (.loop -- open_tail_store
            (.block tailStore)
            (.flags .gt))])),
     (.block finish)])

/-- `sealProg`, in named blocks. -/
def sealNamed : Prog I :=
  (seqs
    [(.block
       [.stpDPre .v8 .v9 64,
        .stpD .v10 .v11 16,
        .stpD .v12 .v13 32,
        .stpD .v14 .v15 48,
        .vg (.adrSym .x11 constsName),
        .ld1 4 .b16 .v24 .x11 false,
        .ld1 3 .b16 .v28 .x5 false,
        .vg (.movz .x .x15 1 0),
        .vg (.movz .x .x8 0 0),
        .vg (.movz .x .x9 0 0),
        .vg (.movz .x .x10 0 0),
        vop (.ins .d2 .v31 0 .x4),
        vop (.ins .d2 .v31 1 .x2),
        .cmpImm .x2 128]),
     (.ite (.flags .le) -- seal_128
       (seqs
         [(.block setup128),
          (.loop -- seal_128_rounds
            (.block
              (doubleRound3 ++
               [.subsImm .x6 .x6 1]))
            (.flags .hi)),
          (.block final128),
          adBlocks,
          adTail])
       (seqs
         [(.block
            [.ld4r .v0 .x11 false,
             vop (.mov .v4 .v24),
             .ld4r .v5 .x5 true,
             vop (.mov .v9 .v28),
             .ld4r .v10 .x5 true,
             vop (.mov .v14 .v29),
             .ld4r .v15 .x5 false,
             vop (.add .s4 .v15 .v15 .v25),
             vop (.mov .v19 .v30),
             .vg (.subImm .x .x5 .x5 32),
             .vg (.movz .x .x6 10 0),
             .vg (.align 5)]),
          (.loop -- seal_init_rounds
            (.block
              (roundA ++ roundB ++
               [.subsImm .x6 .x6 1]))
            (.flags .hi)),
          (.block finalInit),
          adBlocks,
          adTail,
          (.block
            [.movReg .x3 .x0,
             .cmpImm .x2 256]),
          (.ite (.flags .le) -- seal_main
            (.block [])
            (seqs
              [(.block
                 [.ld1 4 .b16 .v20 .x1 true,
                  vop (.logic .eor .v20 .v20 .v0),
                  vop (.logic .eor .v21 .v21 .v5),
                  vop (.logic .eor .v22 .v22 .v10),
                  vop (.logic .eor .v23 .v23 .v15),
                  .st1 4 .b16 .v20 .x0 true,
                  .ld1 4 .b16 .v20 .x1 true,
                  vop (.logic .eor .v20 .v20 .v1),
                  vop (.logic .eor .v21 .v21 .v6),
                  vop (.logic .eor .v22 .v22 .v11),
                  vop (.logic .eor .v23 .v23 .v16),
                  .st1 4 .b16 .v20 .x0 true,
                  .ld1 4 .b16 .v20 .x1 true,
                  vop (.logic .eor .v20 .v20 .v2),
                  vop (.logic .eor .v21 .v21 .v7),
                  vop (.logic .eor .v22 .v22 .v12),
                  vop (.logic .eor .v23 .v23 .v17),
                  .st1 4 .b16 .v20 .x0 true,
                  .ld1 4 .b16 .v20 .x1 true,
                  vop (.logic .eor .v20 .v20 .v3),
                  vop (.logic .eor .v21 .v21 .v8),
                  vop (.logic .eor .v22 .v22 .v13),
                  vop (.logic .eor .v23 .v23 .v18),
                  .st1 4 .b16 .v20 .x0 true,
                  .vg (.subImm .x .x2 .x2 256),
                  .vg (.movz .x .x6 4 0),
                  .vg (.movz .x .x7 6 0)]),
               (.loop -- seal_main_loop
                 (seqs
                   [(.block
                      [.vg (.adrSym .x11 constsName),
                       .ld4r .v0 .x11 false,
                       vop (.mov .v4 .v24),
                       .ld4r .v5 .x5 true,
                       vop (.mov .v9 .v28),
                       .ld4r .v10 .x5 true,
                       vop (.mov .v14 .v29),
                       .ld4r .v15 .x5 false,
                       vop (.add .s4 .v15 .v15 .v25),
                       vop (.mov .v19 .v30),
                       vop (.logic .eor .v20 .v20 .v20),
                       vop (.not .v21 .v20),
                       vop (.sub .s4 .v21 .v25 .v21),
                       vop (.ext .v20 .v21 .v20 12),
                       vop (.add .s4 .v19 .v19 .v20),
                       .vg (.subImm .x .x5 .x5 32),
                       .vg (.align 5)]),
                    (.loop -- seal_main_loop_rounds
                      (seqs
                        [(.loop -- seal_main_loop_rounds_inner
                           (.block
                             (roundA ++ polyBlock ++ roundB ++
                              [.subsImm .x6 .x6 1]))
                           (.flags .ge)),
                         (.block
                           (polyBlock ++
                            [.subsImm .x7 .x7 1]))])
                      (.flags .gt)),
                    (.block finalMain),
                    (.ite (.flags .le) -- seal_main_loop_320
                      (.block [])
                      (.block
                        [.ld1 4 .b16 .v20 .x1 true,
                         vop (.logic .eor .v20 .v20 .v0),
                         vop (.logic .eor .v21 .v21 .v5),
                         vop (.logic .eor .v22 .v22 .v10),
                         vop (.logic .eor .v23 .v23 .v15),
                         .st1 4 .b16 .v20 .x0 true,
                         .ld1 4 .b16 .v20 .x1 true,
                         vop (.logic .eor .v20 .v20 .v1),
                         vop (.logic .eor .v21 .v21 .v6),
                         vop (.logic .eor .v22 .v22 .v11),
                         vop (.logic .eor .v23 .v23 .v16),
                         .st1 4 .b16 .v20 .x0 true,
                         .ld1 4 .b16 .v20 .x1 true,
                         vop (.logic .eor .v20 .v20 .v2),
                         vop (.logic .eor .v21 .v21 .v7),
                         vop (.logic .eor .v22 .v22 .v12),
                         vop (.logic .eor .v23 .v23 .v17),
                         .st1 4 .b16 .v20 .x0 true,
                         .ld1 4 .b16 .v20 .x1 true,
                         vop (.logic .eor .v20 .v20 .v3),
                         vop (.logic .eor .v21 .v21 .v8),
                         vop (.logic .eor .v22 .v22 .v13),
                         vop (.logic .eor .v23 .v23 .v18),
                         .st1 4 .b16 .v20 .x0 true,
                         .ld1 4 .b16 .v20 .x1 true,
                         vop (.logic .eor .v20 .v20 .v4),
                         vop (.logic .eor .v21 .v21 .v9),
                         vop (.logic .eor .v22 .v22 .v14),
                         vop (.logic .eor .v23 .v23 .v19),
                         .st1 4 .b16 .v20 .x0 true,
                         .vg (.subImm .x .x2 .x2 320),
                         .vg (.movz .x .x6 0 0),
                         .vg (.movz .x .x7 10 0)]))])
                 (.flags .gt))]))])),
     sealTail])

/-- `openProg`, in named blocks. -/
def openNamed : Prog I :=
  (seqs
    [(.block
       [.stpDPre .v8 .v9 64,
        .stpD .v10 .v11 16,
        .stpD .v12 .v13 32,
        .stpD .v14 .v15 48,
        .vg (.adrSym .x11 constsName),
        .ld1 4 .b16 .v24 .x11 false,
        .ld1 3 .b16 .v28 .x5 false,
        .vg (.movz .x .x15 1 0),
        .vg (.movz .x .x8 0 0),
        .vg (.movz .x .x9 0 0),
        .vg (.movz .x .x10 0 0),
        vop (.ins .d2 .v31 0 .x4),
        vop (.ins .d2 .v31 1 .x2),
        .cmpImm .x2 128]),
     (.ite (.flags .le) -- open_128
       (seqs
         [(.block setup128),
          (.loop -- open_128_rounds
            (.block
              (doubleRound3 ++
               [.subsImm .x6 .x6 1]))
            (.flags .hi)),
          (.block final128),
          adBlocks,
          adTail,
          (.block
            [.cmpImm .x2 64]),
          (.ite (.flags .lt) -- open_128_store
            (.block [])
            (.block
              ([.ld1 4 .b16 .v20 .x1 true,
                .vg (.umov .x .x11 .v20 0),
                .vg (.umov .x .x12 .v20 1)] ++
               polyAdd ++ polyMul ++
               [.vg (.umov .x .x11 .v21 0),
                .vg (.umov .x .x12 .v21 1)] ++
               polyAdd ++ polyMul ++
               [.vg (.umov .x .x11 .v22 0),
                .vg (.umov .x .x12 .v22 1)] ++
               polyAdd ++ polyMul ++
               [.vg (.umov .x .x11 .v23 0),
                .vg (.umov .x .x12 .v23 1)] ++
               polyAdd ++ polyMul ++
               [vop (.logic .eor .v20 .v20 .v0),
                vop (.logic .eor .v21 .v21 .v5),
                vop (.logic .eor .v22 .v22 .v10),
                vop (.logic .eor .v23 .v23 .v15),
                .st1 4 .b16 .v20 .x0 true,
                .vg (.subImm .x .x2 .x2 64),
                vop (.mov .v0 .v1),
                vop (.mov .v5 .v6),
                vop (.mov .v10 .v11),
                vop (.mov .v15 .v16)]))),
          (.block
            [.vg (.lsr .x .x4 .x2 4),
             .movReg .x3 .x1]),
          (.ite (.vg (.zero .x .x4)) -- open_128_hash
            (.block [])
            (.loop -- open_128_hash_loop
              (.block
                (polyBlock ++
                 [.vg (.subImm .x .x4 .x4 1)]))
              (.vg (.nonzero .x .x4))))])
       (seqs
         [(.block
            [vop (.mov .v0 .v24),
             vop (.mov .v5 .v28),
             vop (.mov .v10 .v29),
             vop (.mov .v15 .v30),
             .vg (.movz .x .x6 10 0),
             .vg (.align 5)]),
          (.loop -- open_init_rounds
            (.block
              (doubleRound1 ++
               [.subsImm .x6 .x6 1]))
            (.flags .hi)),
          (.block
            [vop (.add .s4 .v0 .v0 .v24),
             vop (.add .s4 .v5 .v5 .v28),
             vop (.logic .and .v0 .v0 .v27),
             .vg (.umov .x .x16 .v0 0),
             .vg (.umov .x .x17 .v0 1),
             vop (.mov .v27 .v5),
             .cmpImm .x4 16]),
          adBlocks,
          adTail,
          (.block
            [.movReg .x3 .x1]),
          (.loop -- open_main_loop
            (seqs
              [(.block
                 [.cmpImm .x2 192]),
               (.ite (.flags .ge) -- open_main_body
                 (seqs
                   [(.block
                      [.vg (.adrSym .x11 constsName),
                       .ld4r .v0 .x11 false,
                       vop (.mov .v4 .v24),
                       .ld4r .v5 .x5 true,
                       vop (.mov .v9 .v28),
                       .ld4r .v10 .x5 true,
                       vop (.mov .v14 .v29),
                       .ld4r .v15 .x5 false,
                       .vg (.subImm .x .x5 .x5 32),
                       vop (.add .s4 .v15 .v15 .v25),
                       vop (.mov .v19 .v30),
                       vop (.logic .eor .v20 .v20 .v20),
                       vop (.not .v21 .v20),
                       vop (.sub .s4 .v21 .v25 .v21),
                       vop (.ext .v20 .v21 .v20 12),
                       vop (.add .s4 .v19 .v19 .v20),
                       .vg (.lsr .x .x4 .x2 4),
                       .vg (.subImm .x .x4 .x4 10),
                       .vg (.movz .x .x7 10 0),
                       .vg (.subs .x .x6 .x7 .x4),
                       .vg (.cselc .x .x7 .x7 .x4 .le),
                       .vg (.align 5)]),
                    (.loop -- open_main_rounds
                      (.block
                        (polyBlock ++ roundA ++ polyBlock ++ roundB ++
                         [.subsImm .x7 .x7 1]))
                      (.flags .gt)),
                    (.block
                      [.subsImm .x6 .x6 1]),
                    (.ite (.flags .lt) -- open_main_rounds_short
                      (.block [])
                      (.loop -- open_main_rounds_short_loop
                        (.block
                          (roundA ++ polyBlock ++ roundB ++
                           [.subsImm .x6 .x6 1]))
                        (.flags .ge))),
                    (.block
                      [vop (.logic .eor .v20 .v20 .v20),
                       vop (.not .v21 .v20),
                       vop (.sub .s4 .v21 .v25 .v21),
                       vop (.ext .v20 .v21 .v20 12),
                       vop (.add .s4 .v19 .v19 .v20),
                       vop (.add .s4 .v15 .v15 .v25),
                       .vg (.movz .x .x11 5 0),
                       vop (.dup .s4 .v20 .x11),
                       vop (.add .s4 .v25 .v25 .v20),
                       vop (.perm .zip1 .s4 .v20 .v0 .v1),
                       vop (.perm .zip2 .s4 .v21 .v0 .v1),
                       vop (.perm .zip1 .s4 .v22 .v2 .v3),
                       vop (.perm .zip2 .s4 .v23 .v2 .v3),
                       vop (.perm .zip1 .d2 .v0 .v20 .v22),
                       vop (.perm .zip2 .d2 .v1 .v20 .v22),
                       vop (.perm .zip1 .d2 .v2 .v21 .v23),
                       vop (.perm .zip2 .d2 .v3 .v21 .v23),
                       vop (.perm .zip1 .s4 .v20 .v5 .v6),
                       vop (.perm .zip2 .s4 .v21 .v5 .v6),
                       vop (.perm .zip1 .s4 .v22 .v7 .v8),
                       vop (.perm .zip2 .s4 .v23 .v7 .v8),
                       vop (.perm .zip1 .d2 .v5 .v20 .v22),
                       vop (.perm .zip2 .d2 .v6 .v20 .v22),
                       vop (.perm .zip1 .d2 .v7 .v21 .v23),
                       vop (.perm .zip2 .d2 .v8 .v21 .v23),
                       vop (.perm .zip1 .s4 .v20 .v10 .v11),
                       vop (.perm .zip2 .s4 .v21 .v10 .v11),
                       vop (.perm .zip1 .s4 .v22 .v12 .v13),
                       vop (.perm .zip2 .s4 .v23 .v12 .v13),
                       vop (.perm .zip1 .d2 .v10 .v20 .v22),
                       vop (.perm .zip2 .d2 .v11 .v20 .v22),
                       vop (.perm .zip1 .d2 .v12 .v21 .v23),
                       vop (.perm .zip2 .d2 .v13 .v21 .v23),
                       vop (.perm .zip1 .s4 .v20 .v15 .v16),
                       vop (.perm .zip2 .s4 .v21 .v15 .v16),
                       vop (.perm .zip1 .s4 .v22 .v17 .v18),
                       vop (.perm .zip2 .s4 .v23 .v17 .v18),
                       vop (.perm .zip1 .d2 .v15 .v20 .v22),
                       vop (.perm .zip2 .d2 .v16 .v20 .v22),
                       vop (.perm .zip1 .d2 .v17 .v21 .v23),
                       vop (.perm .zip2 .d2 .v18 .v21 .v23),
                       vop (.add .s4 .v0 .v0 .v24),
                       vop (.add .s4 .v5 .v5 .v28),
                       vop (.add .s4 .v10 .v10 .v29),
                       vop (.add .s4 .v15 .v15 .v30),
                       vop (.add .s4 .v1 .v1 .v24),
                       vop (.add .s4 .v6 .v6 .v28),
                       vop (.add .s4 .v11 .v11 .v29),
                       vop (.add .s4 .v16 .v16 .v30),
                       vop (.add .s4 .v2 .v2 .v24),
                       vop (.add .s4 .v7 .v7 .v28),
                       vop (.add .s4 .v12 .v12 .v29),
                       vop (.add .s4 .v17 .v17 .v30),
                       vop (.add .s4 .v3 .v3 .v24),
                       vop (.add .s4 .v8 .v8 .v28),
                       vop (.add .s4 .v13 .v13 .v29),
                       vop (.add .s4 .v18 .v18 .v30),
                       vop (.add .s4 .v4 .v4 .v24),
                       vop (.add .s4 .v9 .v9 .v28),
                       vop (.add .s4 .v14 .v14 .v29),
                       vop (.add .s4 .v19 .v19 .v30),
                       .ld1 4 .b16 .v20 .x1 true,
                       vop (.logic .eor .v20 .v20 .v0),
                       vop (.logic .eor .v21 .v21 .v5),
                       vop (.logic .eor .v22 .v22 .v10),
                       vop (.logic .eor .v23 .v23 .v15),
                       .st1 4 .b16 .v20 .x0 true,
                       .ld1 4 .b16 .v20 .x1 true,
                       vop (.logic .eor .v20 .v20 .v1),
                       vop (.logic .eor .v21 .v21 .v6),
                       vop (.logic .eor .v22 .v22 .v11),
                       vop (.logic .eor .v23 .v23 .v16),
                       .st1 4 .b16 .v20 .x0 true,
                       .ld1 4 .b16 .v20 .x1 true,
                       vop (.logic .eor .v20 .v20 .v2),
                       vop (.logic .eor .v21 .v21 .v7),
                       vop (.logic .eor .v22 .v22 .v12),
                       vop (.logic .eor .v23 .v23 .v17),
                       .st1 4 .b16 .v20 .x0 true,
                       .vg (.subImm .x .x2 .x2 192),
                       vop (.mov .v0 .v3),
                       vop (.mov .v5 .v8),
                       vop (.mov .v10 .v13),
                       vop (.mov .v15 .v18),
                       .cmpImm .x2 64]),
                    (.ite (.flags .lt) -- open_main_4
                      (.block [])
                      (seqs
                        [(.block
                           [.ld1 4 .b16 .v20 .x1 true,
                            vop (.logic .eor .v20 .v20 .v3),
                            vop (.logic .eor .v21 .v21 .v8),
                            vop (.logic .eor .v22 .v22 .v13),
                            vop (.logic .eor .v23 .v23 .v18),
                            .st1 4 .b16 .v20 .x0 true,
                            .vg (.subImm .x .x2 .x2 64),
                            vop (.mov .v0 .v4),
                            vop (.mov .v5 .v9),
                            vop (.mov .v10 .v14),
                            vop (.mov .v15 .v19),
                            .cmpImm .x2 64]),
                         (.ite (.flags .lt) -- open_main_5
                           (.block [])
                           (.block
                             [.ld1 4 .b16 .v20 .x1 true,
                              vop (.logic .eor .v20 .v20 .v4),
                              vop (.logic .eor .v21 .v21 .v9),
                              vop (.logic .eor .v22 .v22 .v14),
                              vop (.logic .eor .v23 .v23 .v19),
                              .st1 4 .b16 .v20 .x0 true,
                              .vg (.subImm .x .x2 .x2 64)]))]))])
                 (.ite (.vg (.zero .x .x2)) -- open_tail_blocks
                   (.block [])
                   (seqs
                     [(.block
                        [.vg (.lsr .x .x4 .x2 4),
                         .cmpImm .x2 64]),
                      (.ite (.flags .le) -- open_tail_64
                        (seqs
                          [(.block
                             [vop (.mov .v0 .v24),
                              vop (.mov .v5 .v28),
                              vop (.mov .v10 .v29),
                              vop (.mov .v15 .v30),
                              vop (.logic .eor .v23 .v23 .v23),
                              vop (.insE .s4 .v23 0 .v25 0),
                              vop (.add .s4 .v15 .v15 .v23),
                              .vg (.movz .x .x6 10 0),
                              .vg (.sub .x .x6 .x6 .x4)]),
                           (.loop -- open_tail_64_rounds
                             (.block
                               (doubleRound1 ++
                                [.subsImm .x6 .x6 1]))
                             (.flags .gt)),
                           (.ite (.vg (.zero .x .x4)) -- open_tail_64_hash
                             (.block [])
                             (.loop -- open_tail_64_hash_loop
                               (.block
                                 ([.vg (.subImm .x .x4 .x4 1)] ++
                                  polyBlock ++
                                  doubleRound1))
                               (.vg (.nonzero .x .x4)))),
                           (.block
                             [vop (.add .s4 .v0 .v0 .v24),
                              vop (.add .s4 .v5 .v5 .v28),
                              vop (.add .s4 .v10 .v10 .v29),
                              vop (.add .s4 .v15 .v15 .v30),
                              vop (.add .s4 .v15 .v15 .v23)])])
                        (seqs
                          [(.block
                             [.cmpImm .x2 128]),
                           (.ite (.flags .le) -- open_tail_128
                             (seqs
                               [(.block
                                  [vop (.mov .v0 .v24),
                                   vop (.mov .v1 .v24),
                                   vop (.mov .v5 .v28),
                                   vop (.mov .v6 .v28),
                                   vop (.mov .v10 .v29),
                                   vop (.mov .v11 .v29),
                                   vop (.mov .v15 .v30),
                                   vop (.mov .v16 .v30),
                                   vop (.logic .eor .v23 .v23 .v23),
                                   vop (.logic .eor .v22 .v22 .v22),
                                   vop (.insE .s4 .v23 0 .v25 0),
                                   vop (.ins .d2 .v22 0 .x15),
                                   vop (.add .s4 .v22 .v22 .v23),
                                   vop (.add .s4 .v15 .v15 .v22),
                                   vop (.add .s4 .v16 .v16 .v23),
                                   .vg (.movz .x .x6 10 0),
                                   .vg (.sub .x .x6 .x6 .x4)]),
                                (.loop -- open_tail_128_rounds
                                  (.block
                                    (doubleRound2 ++
                                     [.subsImm .x6 .x6 1]))
                                  (.flags .gt)),
                                (.loop -- open_tail_128_hash
                                  (.block
                                    ([.vg (.subImm .x .x4 .x4 1)] ++
                                     polyBlock ++
                                     doubleRound2))
                                  (.vg (.nonzero .x .x4))),
                                (.block
                                  [vop (.add .s4 .v0 .v0 .v24),
                                   vop (.add .s4 .v1 .v1 .v24),
                                   vop (.add .s4 .v5 .v5 .v28),
                                   vop (.add .s4 .v6 .v6 .v28),
                                   vop (.add .s4 .v10 .v10 .v29),
                                   vop (.add .s4 .v11 .v11 .v29),
                                   vop (.add .s4 .v15 .v15 .v30),
                                   vop (.add .s4 .v16 .v16 .v30),
                                   vop (.add .s4 .v15 .v15 .v22),
                                   vop (.add .s4 .v16 .v16 .v23),
                                   .ld1 4 .b16 .v20 .x1 true,
                                   vop (.logic .eor .v20 .v20 .v1),
                                   vop (.logic .eor .v21 .v21 .v6),
                                   vop (.logic .eor .v22 .v22 .v11),
                                   vop (.logic .eor .v23 .v23 .v16),
                                   .st1 4 .b16 .v20 .x0 true,
                                   .vg (.subImm .x .x2 .x2 64)])])
                             (seqs
                               [(.block
                                  [vop (.mov .v0 .v24),
                                   vop (.mov .v1 .v24),
                                   vop (.mov .v2 .v24),
                                   vop (.mov .v5 .v28),
                                   vop (.mov .v6 .v28),
                                   vop (.mov .v7 .v28),
                                   vop (.mov .v10 .v29),
                                   vop (.mov .v11 .v29),
                                   vop (.mov .v12 .v29),
                                   vop (.mov .v15 .v30),
                                   vop (.mov .v16 .v30),
                                   vop (.mov .v17 .v30),
                                   vop (.logic .eor .v23 .v23 .v23),
                                   vop (.logic .eor .v21 .v21 .v21),
                                   vop (.insE .s4 .v23 0 .v25 0),
                                   vop (.ins .d2 .v21 0 .x15),
                                   vop (.add .s4 .v22 .v23 .v21),
                                   vop (.add .s4 .v21 .v22 .v21),
                                   vop (.add .s4 .v15 .v15 .v21),
                                   vop (.add .s4 .v16 .v16 .v23),
                                   vop (.add .s4 .v17 .v17 .v22),
                                   .vg (.movz .x .x7 10 0),
                                   .vg (.subs .x .x6 .x7 .x4),
                                   .vg (.cselc .x .x7 .x7 .x4 .le),
                                   .vg (.sub .x .x4 .x4 .x7)]),
                                (.loop -- open_tail_192_rounds
                                  (.block
                                    (polyBlock ++
                                     doubleRound3 ++
                                     [.subsImm .x7 .x7 1]))
                                  (.flags .gt)),
                                (.block
                                  [.subsImm .x6 .x6 1]),
                                (.ite (.flags .lt) -- open_tail_192_short
                                  (.block [])
                                  (.loop -- open_tail_192_short_loop
                                    (.block
                                      (doubleRound3 ++
                                       [.subsImm .x6 .x6 1]))
                                    (.flags .ge))),
                                (.ite (.vg (.zero .x .x4)) -- open_tail_192_hash
                                  (.block [])
                                  (.loop -- open_tail_192_hash_loop
                                    (.block
                                      (polyBlock ++
                                       [.vg (.subImm .x .x4 .x4 1)]))
                                    (.vg (.nonzero .x .x4)))),
                                (.block
                                  [vop (.add .s4 .v0 .v0 .v24),
                                   vop (.add .s4 .v1 .v1 .v24),
                                   vop (.add .s4 .v2 .v2 .v24),
                                   vop (.add .s4 .v5 .v5 .v28),
                                   vop (.add .s4 .v6 .v6 .v28),
                                   vop (.add .s4 .v7 .v7 .v28),
                                   vop (.add .s4 .v10 .v10 .v29),
                                   vop (.add .s4 .v11 .v11 .v29),
                                   vop (.add .s4 .v12 .v12 .v29),
                                   vop (.add .s4 .v15 .v15 .v30),
                                   vop (.add .s4 .v16 .v16 .v30),
                                   vop (.add .s4 .v17 .v17 .v30),
                                   vop (.add .s4 .v15 .v15 .v21),
                                   vop (.add .s4 .v16 .v16 .v23),
                                   vop (.add .s4 .v17 .v17 .v22),
                                   .ld1 4 .b16 .v20 .x1 true,
                                   vop (.logic .eor .v20 .v20 .v1),
                                   vop (.logic .eor .v21 .v21 .v6),
                                   vop (.logic .eor .v22 .v22 .v11),
                                   vop (.logic .eor .v23 .v23 .v16),
                                   .st1 4 .b16 .v20 .x0 true,
                                   .ld1 4 .b16 .v20 .x1 true,
                                   vop (.logic .eor .v20 .v20 .v2),
                                   vop (.logic .eor .v21 .v21 .v7),
                                   vop (.logic .eor .v22 .v22 .v12),
                                   vop (.logic .eor .v23 .v23 .v17),
                                   .st1 4 .b16 .v20 .x0 true,
                                   .vg (.subImm .x .x2 .x2 128)])]))])),
                      (.block
                        [.cmpImm .x2 192])])))])
            (.flags .ge))])),
     openTail])

set_option maxRecDepth 100000 in
theorem sealProg_eq : sealProg = sealNamed := rfl

set_option maxRecDepth 100000 in
theorem openProg_eq : openProg = openNamed := rfl

end rind.aarch64.chacha20poly1305asm
