import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPosition

/-!
  # RV64 calls on the original signing outputs

  With the saved method equal to one, the SINGLE padding branch
  cannot run. The caller passes the amount and the address of the
  prevector in the original row, advancing its cursors before the
  call. The return tests the updated index against the count.

  Checked claims:
  * Each row call receives the measured amount and script object.
  * The last return reaches lock time with the updated receiver.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open BtcLean.Serialize
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}


/-- The original 40-byte record at the current output index. -/
def outputRow (j : Nat) : Word := Core.Legacy.entry 0x2900000 40 j

/-- The caller may load the aligned amount for every active output. -/
theorem outputRead (bound : j < 2 ^ 17) :
    DataAccess permissions.readable (outputRow j) 8 := by
  apply transactionRead
  rw [outputRow, Core.Legacy.outputAddress bound]
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]


/-- The live output selector passes the full amount and the script
object from this very row, advancing both cursors before the call. -/
theorem OutputLive.rowCall (h : OutputLive entry body bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (limits : Spend.TxLimits body) (active : j < body.outputs.val.length)
    (pos : OutputPosition body j s) (header : HeaderAt s.mem body) :
    CheckedArrives permissions s fun t =>
      t.pc = coreRV64OutputWriterBase ∧ t.regs 1 = coreRV64SignatureHashBase + 1168 ∧
      t.regs 10 = context ∧ t.regs 11 = readLE s.mem (outputRow j) 8 ∧
      t.regs 12 = outputRow j + 8 ∧ OutputRegs (j + 1) t.regs ∧
      OutputLive entry body bytes t ∧ t.mem = s.mem := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  obtain ⟨pc, point⟩ := pos
  rw [ite_eq_left active] at pc
  obtain ⟨index, offset, sel⟩ := point active
  obtain ⟨top, gp, tp⟩ := h.base
  obtain ⟨number, ctx, txreg⟩ := h.args
  have bound := lt_of_lt_of_le active limits.outputs
  have inc : ((word j + 1).truncate 32).signExtend 64 = word (j + 1) := by
    rw [show word j + 1 = word (j + 1) from (BitVec.ofNat_add j 1).symm]
    exact Tokenizer.extend_small (by omega)
  have next : word (40 * j) + 40 = word (40 * (j + 1)) := by
    rw [Nat.mul_add, Nat.mul_one, word, word, BitVec.ofNat_add]
    rfl
  conv => lhs; rw [show s = ⟨coreRV64SignatureHashBase + 1172, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [h.mode, sel, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [txreg, offset, index, inc, next]
  refine ⟨transactionRead (by decide), ?_⟩
  rw [header.outputStart]
  exact ⟨outputRead bound, _, .refl, rfl, rfl, ctx, rfl,
    (BitVec.add_assoc (0x2900000 : Word) (word (40 * j)) 8).symm, ⟨rfl, rfl, sel⟩,
    ⟨⟨top, gp, tp⟩, ⟨number, ctx, txreg⟩, h.mode, h.saved, h.writes, h.stream⟩, rfl⟩

/-- The returned output writer repeats only if the advanced index
is below the count. The final row reaches the lock-time load. -/
theorem OutputLive.rowBack (h : OutputLive entry body bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (limits : Spend.TxLimits body) (fit : j ≤ body.outputs.val.length)
    (pc : s.pc = coreRV64SignatureHashBase + 1168) (regs : OutputRegs j s.regs) :
    CheckedArrives permissions s fun t =>
      OutputPosition body j t ∧ OutputLive entry body bytes t := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  have count := h.args.1
  have n := limits.outputs
  have a : (word j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have b : (word body.outputs.val.length).toNat = body.outputs.val.length :=
    Nat.mod_eq_of_lt (by omega)
  conv => lhs; rw [show s = ⟨coreRV64SignatureHashBase + 1168, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [count, regs.1]
  refine ⟨_, .refl, ⟨?_, fun _ => regs⟩, h.base, h.args, h.mode, h.saved, h.writes, h.stream⟩
  by_cases more : j < body.outputs.val.length
  · have ne : word body.outputs.val.length ≠ word j := by
      intro same
      rw [same, a] at b
      omega
    rw [ite_eq_right (by simpa using ne), ite_eq_left more]
    rfl
  rw [ite_eq_left (by rw [show j = body.outputs.val.length by omega]; simp), ite_eq_right more]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
