import ErdosSwarm.Erdos530Gap78.GridCheck

/-! # Two entries of the 77/78 grid certificate under `gridCheck78` (brief A3b-1)

The entries 17 (centre 17, one witness, 14 blocks) and 112 (centres 373–384, one witness,
52 blocks, all 239 offsets) of `experiments/erdos530/grid-certificate-78/row.json`, printed by
`emit_lean.py --emit 17 112` there, and the kernel's evaluation of `gridCheck78` on them.
The full certificate (113 entries) is brief A3b-3. -/

namespace ErdosSwarm.Erdos530Gap78.GridSample

theorem group17 : gridCheck78 17 17
    [(0x15103830584075d09120aaa0c2a0d960ef21041118812c9140815471689168115a014f31471141413d413ac13981393139913a713ba13cf13e313f313fd1401140013fd13f913f513f113ee13eb13ea13e913e913ea13eb13ec13ed13ed13ee13ee13ee13ed13ed13ec13ec13ec13eb13eb13ec13ed13ee13f013f213f413f513f513f413f113eb13e313da13d113ca13c513c413cb13db13f71423146214a814cd14cb14a1145213e0134d129f11da110210180f220e260d2b0c3d0b830bad0b910a6c096f089607df074006b5063905c6055704e1045a03b302d30131, 6121123)]
    [(14, 0), (28, 0), (42, 0), (56, 0), (69, 0), (82, 0), (95, 0), (217, 0)]
    [(3, 0), (7, 0), (10, 0), (13, 0), (15, 0), (217, 0)] = true := by
  decide +kernel

theorem group112 : gridCheck78 373 384
    [(0x1530387058a0765091c0ab50c370da40f011052119a12dd141d155f16a5169e15bd1511148f143113ee13c213a713991397139e13ac13c113dc13fa141a143d1467149d14cf14dc14c114801417138412c411e51122111810eb108a0ffb0f3e0e4f0d4e0c9f0c3a0c220c5a0cf20d630d5c0d470c990c330c250c630ced0dc70ece0fa1104710bf11081115116f1257132b13d6145514ab14da14e114bf1482144d141e13f413ce13ae1398138d138d139a13b713e7142c148e151115bf16a016a71561141f12de119b10520f010da30c360ab5091b0764058a03870153, 6146598)]
    [(1, 0), (3, 0), (6, 0), (9, 0), (12, 0), (16, 0), (20, 0), (24, 0), (28, 0), (33, 0), (38, 0), (43, 0), (48, 0), (53, 0), (58, 0), (63, 0), (68, 0), (73, 0), (77, 0), (81, 0), (85, 0), (89, 0), (93, 0), (97, 0), (102, 0), (110, 0), (217, 0)]
    [(2, 0), (6, 0), (10, 0), (14, 0), (18, 0), (22, 0), (26, 0), (31, 0), (36, 0), (41, 0), (46, 0), (51, 0), (56, 0), (61, 0), (66, 0), (71, 0), (75, 0), (79, 0), (83, 0), (87, 0), (91, 0), (95, 0), (99, 0), (105, 0), (217, 0)] = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap78.GridSample
