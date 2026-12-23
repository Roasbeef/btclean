import BtcLean.Impl.ISA.RV64.VerifyZeroKeyAdvance

/-!
  # The next allocation after publishing HASH160 of an empty key

  Checked claims:
  * The digest copy, release and remaining instructions preserve the updated tag.
  * The three occupied items leave the fourth payload position free.
  * The release of the temporary is answered by the same service.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (headers payload Earlier)
open VerifySequenceFixture (live)
open VerifySequencePool (index permissions respond deleted moved unchanged)
open Flagged (zeroKeyReply zeroKeyReply_other zeroKeyReply_of_pc backupReply)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {out t u : State}

/-- The original release at the measured sized-delete entry is
also the exact response of the common service. -/
theorem Released.replayZeroKey (h : Released u t) :
    ∃ call back, CheckedTrace permissions u call ∧ call.pc = coreRV64SizedDeleteBase ∧
      call.regs 1 = coreRV64EvalScriptBase + 1992 ∧ call.regs 10 = Core.SequencePool.reader 20 ∧
      call.regs 11 = 20 ∧ zeroKeyReply call = some back ∧ CheckedTrace permissions back t := by
  obtain ⟨call, back, path, target, _, _, ra, _, _, ptr, _, size, _, reply, _, last, _⟩ := h
  exact ⟨call, back, path, target, ra, ptr, size,
    zeroKeyReply_of_pc (by rw [target]; decide) reply, last⟩

private theorem transferIndex {keep : Word → Prop} {link sp src dst : Word} {n : Nat}
    (path : Memmove.Via permissions keep zeroKeyReply 0x5300 link sp src dst n t u) :
    index u.mem = index t.mem := by
  obtain ⟨call, run, req, ra, top, target, input, result, effect⟩ := path
  have ne : call.pc ≠ coreRV64OperatorNewBase := by rw [req.1]; decide
  rw [zeroKeyReply_other (fun h => ne h.1), backupReply, ite_eq_right (by simp [ne])]
    at result
  have reply : respond call = some u := by
    cases h : respond call <;> rw [h] at result
    · contradiction
    exact result
  exact moved (keep := keep) (link := link) (sp := sp) (src := src) (dst := dst) (n := n)
    ⟨call, run, req, ra, top, target, input, reply, effect⟩

/-- After the concrete digest allocation, copy and temporary
release, the allocator points exactly at the fourth slot. -/
theorem EmptyStacked.index (run : EmptyStacked ptr address array fresh signature key out t) :
    VerifySequencePool.index t.mem = 3 := by
  obtain ⟨_, copy, back⟩ := run.1
  obtain ⟨b, _, alloc, path, _, _, move, _⟩ := copy
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := alloc
  have start : VerifySequencePool.index b.mem = 3 := by
    rw [mem, stamped, VerifySequencePool.index, readLE_store64]
    decide
  obtain ⟨_, _, publish, target, _, _, _, _, _, _, _, _, _, reply, _, last, _⟩ := back
  have copied := (transferIndex move).trans ((unchanged path).trans start)
  exact (unchanged last).trans ((deleted target reply).trans ((unchanged publish).trans copied))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The signature, null key and actual digest are below the
allocation slot corresponding to their combined depth. -/
theorem EmptyHistory.earlier
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    Earlier live [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)] := by
  obtain ⟨_, _, _, _, earlier, _⟩ := origin
  exact (earlier sa kb).append (data := Hash160.hash160 key) (by simp)
    (by rw [Hash160.hash160_length]; decide)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
