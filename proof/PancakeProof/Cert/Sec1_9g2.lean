import PancakeProof.Cert.Sec1_9g2A
import PancakeProof.Cert.Sec1_9g2B

/-! Auto-generated parent module `PancakeProof.Cert.Sec1_9g2` combining split subtrees. -/

namespace Pancake.Proof.Cert

def tree_sec1_s9_g2 : CertTree := .gapPeek 2 .bot sec1_s9_g2_te sec1_s9_g2_tb sec1_s9_g2_ts
theorem checked_sec1_s9_g2 : checkTree (rootState (.sec1 .s9 .g2)) tree_sec1_s9_g2 = true :=
  checkTree_gapPeek_of (stE := ⟨[.blk 0 1, .gap, .sing 2, .sing 5, .gap, .blk 3 4, .sing 7, .gap], [(5, 7), (0, 4), (1, 2)], false, 8⟩) (stB := ⟨[.blk 0 1, .gap, .sing 2, .sing 5, .gap, .blk 3 4, .gap, .blk 8 9, .sing 7, .gap], [(5, 7), (0, 4), (1, 2)], false, 10⟩) (stS := ⟨[.blk 0 1, .gap, .sing 2, .sing 5, .gap, .blk 3 4, .gap, .sing 8, .sing 7, .gap], [(5, 7), (0, 4), (1, 2)], false, 10⟩) rfl sec1_s9_g2_pe sec1_s9_g2_pb sec1_s9_g2_ps

end Pancake.Proof.Cert
