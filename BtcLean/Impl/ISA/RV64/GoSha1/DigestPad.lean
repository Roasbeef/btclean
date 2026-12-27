import BtcLean.Impl.ISA.GoDigest
import BtcLean.Impl.ISA.RV64.GoSha1.DigestCall
import BtcLean.Impl.ISA.RV64.GoSha1.DigestFrame
import BtcLean.Impl.ISA.RV64.GoSha1.Write
import BtcLean.Impl.ISA.RV64.WideClear

/-!
  # The padding in btcd's SHA-1 digest on RV64

  Checked claims:
  * `leads_zeros`: checkSum clears the array for the padding.
  * `leads_length`, `leads_pad`: it writes the padding of the message and calls
    Write. The digest then covers the padded message.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n k : Nat}
  {msg : List UInt8}

set_option maxRecDepth 65536

/-- The function clears the bytes of the result. -/
theorem leads_enter (prog : Program p m) (call : DigestCall p m r msg) :
    Leads p lib ⟨1362664#64, r, m⟩ fun t => t.pc = 1362784#64 ∧ t.regs 10 = r 10 ∧
      DigestFrame p m r [(r 2 - 296#64, 296), (r 2 + 8#64, 32)] t.regs t.mem := by
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call
  have code := prog.methods .sha1CheckSum
  rv_run code
  refine leads_branch (fun _ => ?_) fun no =>
    absurd (room.large (k := 8) (by decide) (by decide)) no
  rv_run code 120
  refine .done ⟨rfl, ?_, ‹_›, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  all_goals rv_fact

/-- The function clears the array for the padding. -/
theorem leads_zeros (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : DigestCall p m r msg) (u10 : u 10 = r 10)
    (stage : DigestFrame p m r [(r 2 - 296#64, 296), (r 2 + 8#64, 32)] u heap) :
    Leads p lib ⟨1362784#64, u, heap⟩ fun t =>
      t.pc = 1362860#64 ∧ t.regs 10 = r 10 ∧ t.regs 5 = BitVec.ofNat 64 msg.length ∧
        (∀ j < 72, t.mem (r 2 - 92#64 + BitVec.ofNat 64 j) = 0) ∧
        DigestFrame p m r [(r 2 - 296#64, 296), (r 2 + 8#64, 32)] t.regs t.mem := by
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, changes⟩ := stage
  have code := prog.methods .sha1CheckSum
  have sum : readLE m (r 10 + 96#64) 8 = BitVec.ofNat 64 msg.length := stream.total
  have flag : Shown p.readable 1 (11122643#64, 1) := prog.flag
  have off : readLE heap 11122643#64 1 = 0#64 := prog.off
  rv_run code
  rv_run code 158
  refine (leads_clear (n := 9) (d := 11) (a := r 2 + 18446744073709551524#64)
    (exit := 1362860#64) rfl (by decide) (by decide) keep ?_).bind ?_
  · intro i lt heap same
    have code := code.frozen same
    rv_round code lt
  intro ⟨pc, q, h⟩ ⟨at_, regs, zeroed, zero, same⟩
  simp only [Nat.reduceMul] at at_ regs zeroed zero same
  subst at_ regs
  rw [show r 2 + 18446744073709551524#64 = r 2 - 92#64 from
    (BitVec.sub_eq_add_neg (r 2) 92#64).symm] at zero
  refine .done ⟨rfl, ?_, ?_, zero, prog.frozen same, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  all_goals first | region | rv_fact

set_option maxHeartbeats 1000000 in
-- Many stores of single bytes are in the memory.
/-- The end of the padding is the length. Then Write takes the padding. -/
theorem leads_length {t : Nat} (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : DigestCall p m r msg)
    (stage : DigestFrame p m r [(r 2 - 296#64, 296), (r 2 + 8#64, 32)] u heap)
    (u10 : u 10 = r 10) (u5 : u 5 = BitVec.ofNat 64 msg.length) (u6 : u 6 = BitVec.ofNat 64 t)
    (size : t = GoDigest.padSize msg.length)
    (zero : ∃ old, (∀ j < 72, old (r 2 - 92#64 + BitVec.ofNat 64 j) = 0) ∧
      Changes [(r 2 - 92#64, 1)] old heap) (mark : readLE heap (r 2 - 92#64) 1 = 128#64) :
    Leads p lib ⟨1362900#64, u, heap⟩ fun t => t.pc = 1362998#64 ∧
      DigestFrame p m r [(r 10, 104), (r 2 - 296#64, 296), (r 2 + 8#64, 32)] t.regs t.mem ∧
        GoShortDigest.Stream .sha1 t.mem (r 10)
          (msg ++ Core.ShortHash.sha1.padding msg.length) := by
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, changes⟩ := stage
  have code := prog.methods .sha1CheckSum
  have bound := GoDigest.padSize_bounds msg.length
  rw [← size] at bound
  obtain ⟨some, bound⟩ := bound
  rv_run code
  refine leads_branch (fun h => ?_) fun _ => ?_
  · exact absurd h (by clear * - some bound; bv_omega)
  rv_run code
  refine leads_branch (fun h => ?_) fun _ => ?_
  · exact absurd h (by clear * - some bound; bv_omega)
  rv_run code 268
  have slot : (BitVec.ofNat 64 t &&&
      (BitVec.ofNat 64 t + 18446744073709551544#64).sshiftRight 63) +
        (r 2 + 18446744073709551524#64) = r 2 + (18446744073709551524#64 + BitVec.ofNat 64 t) := by
    rw [show 18446744073709551544#64 = -BitVec.ofNat 64 72 from rfl, ← BitVec.sub_eq_add_neg,
      count_mask (by omega) (by decide), ite_eq_left (by omega), BitVec.and_allOnes,
      BitVec.add_comm, BitVec.add_assoc]
  simp only [slot]
  rv_run code
  rv_go_call leads_write (n := t + 8) (c := 72) (msg := msg) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨Nat.mod_one _, by simp only [↓readPut]; region⟩,
      (BitVec.ofNat_add t 8).symm, ?_, ?_, ?_, (by
        simp only [↓readPut]
        refine stream.changes (qs := [(r 2 - 296#64, 296), (r 2 + 8#64, 32)]) ?_ ?_
          <;> region), ?_, ?_, ?_⟩
    with q h₄ after ⟨a0, a1, a2, held⟩
  simp only [writes, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at after
  obtain ⟨old, zero, one⟩ := zero
  rw [show r 2 + 18446744073709551524#64 = r 2 - 92#64 from
    (BitVec.sub_eq_add_neg (r 2) 92#64).symm,
    GoDigest.slice_padding (n := msg.length) (s := (r 2 + 40#64, 8)) size zero ?_ ?_ ?_ rfl
      ?_] at held
  · clear one zero
    refine .done ⟨rfl, ⟨‹_›, ?_, ?_, ?_, ?_, ?_⟩, held⟩
    all_goals dsimp only
    all_goals first | region | rv_fact
  · refine (one.mono (List.forall_mem_singleton.mpr (.head _))).trans ?_
    clear one changes
    region
  · region
  · rv_fact
  · intro i lt
    interval_cases i <;> simp only [readMemory] <;> rfl

/-- The part up to the call of Write. -/
theorem leads_pad (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : DigestCall p m r msg)
    (stage : DigestFrame p m r [(r 2 - 296#64, 296), (r 2 + 8#64, 32)] u heap)
    (u10 : u 10 = r 10) (u5 : u 5 = BitVec.ofNat 64 msg.length)
    (zero : ∀ j < 72, heap (r 2 - 92#64 + BitVec.ofNat 64 j) = 0) :
    Leads p lib ⟨1362860#64, u, heap⟩ fun t => t.pc = 1362998#64 ∧
      DigestFrame p m r [(r 10, 104), (r 2 - 296#64, 296), (r 2 + 8#64, 32)] t.regs t.mem ∧
        GoShortDigest.Stream .sha1 t.mem (r 10)
          (msg ++ Core.ShortHash.sha1.padding msg.length) := by
  have call' := call
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call'
  obtain ⟨prog, u2, u27, ra, ptr, changes⟩ := stage
  have code := prog.methods .sha1CheckSum
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  rv_run code
  rw [GoDigest.rest_word _ (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_ <;> rw [toNat_small (by omega)] at h
  · rv_run code 236
    refine leads_length keep call ⟨‹_›, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ rfl ⟨heap, zero, ?_⟩ ?_
    all_goals try rv_fact
    · rw [GoDigest.padSize]
      split
      all_goals bv_omega
    · rfl
  · rv_run code 236
    refine leads_length keep call ⟨‹_›, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ rfl ⟨heap, zero, ?_⟩ ?_
    all_goals try rv_fact
    · rw [GoDigest.padSize]
      split
      all_goals bv_omega
    · rfl

end BtcLean.Impl.ISA.RV64.GoSha1
