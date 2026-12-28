import BtcLean.Impl.ISA.RV64.GoSha256.DigestCall
import BtcLean.Impl.ISA.RV64.GoSha256.DigestStage
import BtcLean.Impl.ISA.RV64.GoSha256.Write
import BtcLean.Impl.ISA.RV64.WideClear
import BtcLean.Impl.ISA.RV64.WideDuplicate

/-!
  # The padding in btcd's SHA-256 digest on RV64

  Checked claims:
  * `leads_zeros`: checkSum clears the arrays of the result and the padding.
  * `leads_length`, `leads_pad`: it writes the padding of the message and calls
    Write. The digest then covers the padded message.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n k : Nat}
  {msg : List UInt8}

set_option maxRecDepth 65536

set_option maxHeartbeats 1000000 in
-- Many stores of single bytes are in the memory.
/-- The end of the padding is the length. Then Write takes the padding. -/
theorem leads_length {t : Nat} (prog : Program p heap)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : DigestCall p m r msg) (u2 : u 2 = r 2 - 144#64) (u27 : u 27 = r 27)
    (u10 : u 10 = r 10) (u5 : u 5 = BitVec.ofNat 64 msg.length) (u6 : u 6 = BitVec.ofNat 64 t)
    (size : t = GoDigest.padSize msg.length) (ra : readLE heap (r 2 - 144#64) 8 = r 1)
    (changes : Changes [(r 2 - 304#64, 304), (r 2 + 8#64, 40)] m heap)
    (zero : ∃ old, (∀ j < 72, old (r 2 - 104#64 + BitVec.ofNat 64 j) = 0) ∧
      Changes [(r 2 - 104#64, 1)] old heap) (mark : readLE heap (r 2 - 104#64) 1 = 128#64) :
    Leads p lib ⟨4179846#64, u, heap⟩ fun t =>
      t.pc = 4179948#64 ∧ DigestStage p m r msg t.regs t.mem := by
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call
  have code := prog.methods .sha256CheckSum
  have bound := GoDigest.padSize_bounds msg.length
  rw [← size] at bound
  obtain ⟨some, bound⟩ := bound
  rv_run code
  refine leads_branch (fun h => ?_) fun _ => ?_
  · exact absurd h (by clear * - some bound; bv_omega)
  rv_run code
  refine leads_branch (fun h => ?_) fun _ => ?_
  · exact absurd h (by clear * - some bound; bv_omega)
  rv_run code 200
  have slot : (BitVec.ofNat 64 t &&&
      (BitVec.ofNat 64 t + 18446744073709551544#64).sshiftRight 63) +
        (r 2 + 18446744073709551512#64) = r 2 + (18446744073709551512#64 + BitVec.ofNat 64 t) := by
    rw [show 18446744073709551544#64 = -BitVec.ofNat 64 72 from rfl, ← BitVec.sub_eq_add_neg,
      count_mask (by omega) (by decide), ite_eq_left (by omega), BitVec.and_allOnes,
      BitVec.add_comm, BitVec.add_assoc]
  simp only [slot]
  rv_run code
  rv_go_call leads_write (n := t + 8) (c := 72) (msg := msg) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨Nat.mod_one _, by simp only [↓readPut]; region⟩,
      (BitVec.ofNat_add t 8).symm, ?_, ?_, ?_, (by
        simp only [↓readPut]
        refine GoDigest.stream_changes stream (qs := [(r 2 - 304#64, 304), (r 2 + 8#64, 40)]) ?_ ?_
          <;> region), ?_, ?_, ?_⟩
    with q h₄ after ⟨a0, a1, a2, held⟩
  simp only [writes, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at after
  obtain ⟨old, zero, one⟩ := zero
  rw [show r 2 + 18446744073709551512#64 = r 2 - 104#64 from
    (BitVec.sub_eq_add_neg (r 2) 104#64).symm,
    GoDigest.slice_padding (n := msg.length) (s := (r 2 + 40#64, 8)) size zero ?_ ?_ ?_ rfl
      ?_] at held
  · clear one zero
    refine .done ⟨rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, held⟩
    all_goals dsimp only
    all_goals first | region | rv_fact
  · refine (one.mono (List.forall_mem_singleton.mpr (.head _))).trans ?_
    clear one changes
    region
  · region
  · rv_fact
  · intro i lt
    interval_cases i <;> simp only [readMemory] <;> rfl

/-- The state after both arrays are cleared. -/
structure ZeroStage (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - 144#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The digest. -/
  digest : u 10 = r 10
  /-- The number of bytes of the message. -/
  total : u 5 = BitVec.ofNat 64 msg.length
  /-- The saved return address. -/
  link : readLE heap (r 2 - 144#64) 8 = r 1
  /-- The memory that differs. -/
  changes : Changes [(r 2 - 304#64, 304), (r 2 + 8#64, 40)] m heap
  /-- The array for the padding. -/
  zero : ∀ j < 72, heap (r 2 - 104#64 + BitVec.ofNat 64 j) = 0

set_option maxHeartbeats 400000 in
-- The proof runs through two loops.
/-- The function clears the array of the result and that of the padding. -/
theorem leads_zeros (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : DigestCall p m r msg) : Leads p lib ⟨4179680#64, r, m⟩ fun t =>
      t.pc = 4179806#64 ∧ ZeroStage p m r msg t.regs t.mem := by
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call
  have code := prog.methods .sha256CheckSum
  have sum : readLE m (r 10 + 104#64) 8 = BitVec.ofNat 64 msg.length := stream.total
  rv_run code
  refine leads_branch (fun _ => ?_) fun no =>
    absurd (room.large (k := 16) (by decide) (by decide)) no
  rv_run code 40
  refine (leads_clear (n := 4) (d := 5) (a := r 2 + 8#64)
    (exit := 4179758#64) rfl (by decide) (by decide) keep ?_).bind ?_
  · intro i lt heap same
    have code := code.frozen same
    rv_round code lt
  intro ⟨pc, q, h⟩ ⟨at_, regs, zeroed, zero, same⟩
  simp only [Nat.reduceMul] at at_ regs zeroed zero same
  subst at_ regs
  have prog := prog.frozen same
  have code := code.frozen same
  rv_run code 88
  refine (leads_clear (n := 9) (d := 11) (a := r 2 + 18446744073709551512#64)
    (exit := 4179806#64) rfl (by decide) (by decide) keep ?_).bind ?_
  · intro i lt heap same
    have code := code.frozen same
    rv_round code lt
  intro ⟨pc, q, h₂⟩ ⟨at_, regs, zeroed₂, zero₂, same⟩
  simp only [Nat.reduceMul] at at_ regs zeroed₂ zero₂ same
  subst at_ regs
  rw [show r 2 + 18446744073709551512#64 = r 2 - 104#64 from
    (BitVec.sub_eq_add_neg (r 2) 104#64).symm] at zero₂
  refine .done ⟨rfl, prog.frozen same, ?_, ?_, ?_, ?_, ?_, ?_, zero₂⟩
  all_goals dsimp only
  all_goals first | region | rv_fact

/-- The part up to the call of Write. -/
theorem leads_pad (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : DigestCall p m r msg) (stage : ZeroStage p m r msg u heap) :
    Leads p lib ⟨4179806#64, u, heap⟩ fun t =>
      t.pc = 4179948#64 ∧ DigestStage p m r msg t.regs t.mem := by
  have call' := call
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call'
  obtain ⟨prog, u2, u27, u10, u5, ra, changes, zero⟩ := stage
  have code := prog.methods .sha256CheckSum
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  rv_run code
  rw [GoDigest.rest_word _ (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_ <;> rw [toNat_small (by omega)] at h
  · rv_run code 166
    refine leads_length ‹_› keep call ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ⟨heap, zero, ?_⟩ ?_
    all_goals try rv_fact
    · rw [GoDigest.padSize]
      split
      all_goals bv_omega
    · rfl
  · rv_run code 166
    refine leads_length ‹_› keep call ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ⟨heap, zero, ?_⟩ ?_
    all_goals try rv_fact
    · rw [GoDigest.padSize]
      split
      all_goals bv_omega
    · rfl

end BtcLean.Impl.ISA.RV64.GoSha256
