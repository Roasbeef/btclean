import BtcLean.Impl.ISA.Spend.LegacyHashParsedKey
import BtcLean.Impl.ISA.X86.VerifyUnlockDerReach

/-!
  # An x86-64 rejection after successful SEC1 parsing

  The generator is a valid uncompressed SEC1 key. The verifier must
  therefore enter the lax DER routine. Its initializer returns one,
  but the zero signature length then makes the DER and verifier
  routines return zero.

  Checked claims:
  * The selected 0x83 input reaches the nested initializer and both
    actual RETs with the three distinct result observations.
  * The independent clear-flags Script verdict for the same input
    and spent coin is false.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample

open BtcLean.Impl.ISA.EvalImages
open Spend.LegacyHashExample (parsedSingleton parsedSingleton_fields parsedSingleton_key)
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

/-- The key and compact responses both report success. The DER
parser and verifier return zero to their respective callers. -/
theorem parsed_empty (encode : Point → Vector UInt8 64) :
    let f := parsedSingleton
    ∃ array ptr address v u t d y k b e w q out z,
      LegacyHashReturn f.tx 2 f.coin f.hash f.signature.data f.key.data
        ptr address array 0x83 v u t d y ∧
      AtPublicParser f.key.data y k ∧ PublicReply encode k b ∧ (b.regs 0).truncate 32 = 1 ∧
      AtDerEntry f.signature.data y b e ∧ e.regs 2 = 0 ∧
      AtCompact e w ∧ CompactReply w q ∧ (q.regs 0).truncate 32 = 1 ∧
      DerRejected y e q out ∧ out.regs 0 = 0 ∧
      Returns permissions out (· = z) ∧ VerifyFailed y z ∧
      z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧ z.regs 0 = 0 ∧
      Script.scriptCheck .none (List.replicate 3 f.coin) 2 f.tx = false := by
  intro f
  let _ := Core.Legacy.caller f.tx 2 f.coin
  have last : f.signature.data.getLast? = some 0x83 := by
    rw [show f.signature.data = [0x83] from parsedSingleton_fields.1]
    rfl
  have empty : f.signature.data.dropLast = [] := by
    rw [show f.signature.data = [0x83] from parsedSingleton_fields.1]
    rfl
  obtain ⟨array, ptr, address, _, v, u, t, d, y, route⟩ :=
    (reachLegacySingle f.limits f.selected f.seq f.pk f.size f.same f.good last
      parsedSingleton_fields.2.2.1 parsedSingleton_fields.2.2.2).witness
  obtain ⟨k, all⟩ :=
    route.emptyVerified f.size (f.seq.bounds f.signature (by simp)).2 f.good empty encode
  obtain ⟨b, z, entry, pub, post, either⟩ := all.witness
  have passed : Spend.keyParses f.key.data = true := parsedSingleton_key.2
  obtain ⟨_, e, w, q, out, der, init, reply, failed, ret⟩ :=
    either.resolve_left fun bad => Bool.false_ne_true (bad.1.symm.trans passed)
  refine ⟨array, ptr, address, v, u, t, d, y, k, b, e, w, q, out, z, route,
    entry, pub, ?_, der, ?_, init, reply, reply.zeroes.result, failed, failed.result,
    ret, post, post.site.1, post.result, ?_⟩
  · rw [entry.request.code entry.bound pub, Core.SecpParse.keyCode, passed]
    rfl
  · rw [der.args.2.2, empty]
    rfl
  exact (route.agrees (by decide) f.selected (by rfl) f.seq f.pk f.size f.same f.good).symm.trans
    (route.emptyTest empty)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample
