import PancakeProof.Cert.Sec1_8g1A
import PancakeProof.Cert.Sec1_8g1B

/-! Auto-generated parent module `PancakeProof.Cert.Sec1_8g1` combining split subtrees. -/

namespace Pancake.Proof.Cert

def tree_sec1_s8_g1 : CertTree := .gapPeek 0 .top sec1_s8_g1_te sec1_s8_g1_tb sec1_s8_g1_ts
theorem checked_sec1_s8_g1 : checkTree (rootState (.sec1 .s8 .g1)) tree_sec1_s8_g1 = true :=
  checkTree_gapPeek_of (stE := ⟨[.blk 0 1, .blk 2 3, .sing 5, .gap, .sing 7, .gap, .sing 4, .gap], [(5, 7), (0, 3), (1, 4)], false, 8⟩) (stB := ⟨[.blk 0 1, .blk 8 9, .gap, .blk 2 3, .sing 5, .gap, .sing 7, .gap, .sing 4, .gap], [(5, 7), (0, 3), (1, 4)], false, 10⟩) (stS := ⟨[.blk 0 1, .sing 8, .gap, .blk 2 3, .sing 5, .gap, .sing 7, .gap, .sing 4, .gap], [(5, 7), (0, 3), (1, 4)], false, 10⟩) rfl sec1_s8_g1_pe sec1_s8_g1_pb sec1_s8_g1_ps

end Pancake.Proof.Cert
