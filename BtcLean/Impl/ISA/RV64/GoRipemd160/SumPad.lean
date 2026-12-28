import BtcLean.Impl.ISA.GoRipemdBytes
import BtcLean.Impl.ISA.RV64.GoMove.Move
import BtcLean.Impl.ISA.RV64.GoRipemd160.SumFrame
import BtcLean.Impl.ISA.RV64.GoRipemd160.Write
import BtcLean.Impl.ISA.RV64.WideClear

/-!
  # The padding in btcd's RIPEMD-160 digest on RV64

  Checked claims:
  * `leads_copied`, `leads_zeros`: Sum copies the digest and clears the array
    for the padding.
  * `leads_mark`, `leads_length`: it adds the byte 0x80, the zeros and the
    length to the copy. The copy then covers the padded message.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n k : Nat}
  {msg : List UInt8}

set_option maxRecDepth 65536

/-- Sum works on a copy of the digest. -/
theorem leads_copied (prog : Program p m) (call : SumCall p m r msg) :
    Leads p lib ⟨2842360#64, r, m⟩ fun t => t.pc = 2842530#64 ∧
      (t.regs 5 = BitVec.ofNat 64 msg.length ∧ t.regs 6 = r 2 - 128#64 ∧
        t.regs 7 = r 2 - 240#64 ∧ t.regs 8 = r 2 - 176#64) ∧
      SumFrame p m r t.regs t.mem ∧
        readLE t.mem (r 2 - 136#64) 8 = BitVec.ofNat 64 msg.length ∧
          GoShortDigest.Stream .ripemd160 t.mem (r 2 - 128#64) msg := by
  obtain ⟨link, stack, args, guard, room, digest, dst, size, cap, stream, total, apart⟩ := call
  have code := prog.methods .ripemd160Sum
  have sum : readLE m (r 10 + 96#64) 8 = BitVec.ofNat 64 msg.length := stream.total
  rv_run code
  refine leads_branch (fun _ => ?_) fun no =>
    absurd (room.large (k := 160) (by decide) (by decide)) no
  rv_run code 170
  refine .done ⟨rfl, ⟨?_, ?_, ?_, ?_⟩, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals dsimp only
  rotate_left 12
  · refine stream.copy (GoMove.copy_words (w := 13) fun i lt => ?_)
    interval_cases i <;> simp only [Nat.reduceMul, readMemory, BitVec.add_zero]
  all_goals rv_fact

/-- Sum clears the array for the padding. -/
theorem leads_zeros (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SumCall p m r msg) (stage : SumFrame p m r u heap)
    (regs : u 5 = BitVec.ofNat 64 msg.length ∧ u 6 = r 2 - 128#64 ∧ u 7 = r 2 - 240#64 ∧
      u 8 = r 2 - 176#64) (sum : readLE heap (r 2 - 136#64) 8 = BitVec.ofNat 64 msg.length)
    (held : GoShortDigest.Stream .ripemd160 heap (r 2 - 128#64) msg) :
    Leads p lib ⟨2842530#64, u, heap⟩ fun t => t.pc = 2842568#64 ∧
      (t.regs 5 = BitVec.ofNat 64 msg.length ∧ t.regs 6 = r 2 - 128#64) ∧
      SumFrame p m r t.regs t.mem ∧
        readLE t.mem (r 2 - 136#64) 8 = BitVec.ofNat 64 msg.length ∧
          GoShortDigest.Stream .ripemd160 t.mem (r 2 - 128#64) msg ∧
            ∀ j < 64, t.mem (r 2 - 240#64 + BitVec.ofNat 64 j) = 0 := by
  obtain ⟨link, stack, args, guard, room, digest, dst, -, -, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, cap, changes⟩ := stage
  obtain ⟨u5, u6, u7, u8⟩ := regs
  have code := prog.methods .ripemd160Sum
  rw [show r 2 - 240#64 = r 2 + 18446744073709551376#64 from BitVec.sub_eq_add_neg _ _] at u7 ⊢
  refine (leads_clear (n := 8) (d := 7) (a := r 2 + 18446744073709551376#64)
    (exit := 2842568#64) u7 (by decide) (by decide) keep ?_).bind ?_
  · intro i lt heap same
    have code := code.frozen same
    rv_round code lt
  intro ⟨pc, q, h⟩ ⟨at_, regs, zeroed, zero, same⟩
  simp only [Nat.reduceMul] at at_ regs zeroed zero same
  subst at_ regs
  refine .done ⟨rfl, ⟨?_, ?_⟩, ⟨prog.frozen same, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    held.changes zeroed (by region), zero⟩
  all_goals dsimp only
  all_goals first | region | rv_fact

/-- Sum adds the byte 0x80 and zeros to the copy. -/
theorem leads_mark (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SumCall p m r msg) (stage : SumFrame p m r u heap)
    (regs : u 5 = BitVec.ofNat 64 msg.length ∧ u 6 = r 2 - 128#64)
    (sum : readLE heap (r 2 - 136#64) 8 = BitVec.ofNat 64 msg.length)
    (held : GoShortDigest.Stream .ripemd160 heap (r 2 - 128#64) msg)
    (zero : ∀ j < 64, heap (r 2 - 240#64 + BitVec.ofNat 64 j) = 0) {z : Nat}
    (split : 1 + z = GoDigest.padSize msg.length) :
    Leads p lib ⟨2842568#64, u, heap⟩ fun t => t.pc = 2842632#64 ∧
      SumFrame p m r t.regs t.mem ∧
        readLE t.mem (r 2 - 136#64) 8 = BitVec.ofNat 64 msg.length ∧
          GoShortDigest.Stream .ripemd160 t.mem (r 2 - 128#64)
            (msg ++ 128 :: List.replicate z 0) := by
  obtain ⟨link, stack, args, guard, room, digest, dst, -, -, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, cap, changes⟩ := stage
  obtain ⟨u5, u6⟩ := regs
  have code := prog.methods .ripemd160Sum
  have bound := GoDigest.padSize_bounds msg.length
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  have front : slice (Btcd.RiscV.storeLE 1 heap (r 2 - 240#64) 18446744073709551488#64)
      (r 2 - 240#64) (1 + z) = 128 :: List.replicate z 0 := by
    refine GoDigest.slice_front ?_ fun j lt => ?_
    · simp only [readMemory]
      rfl
    · have same : Changes [(r 2 - 240#64, 1)] heap
        (Btcd.RiscV.storeLE 1 heap (r 2 - 240#64) 18446744073709551488#64) := by region
      rw [same _ (List.forall_mem_singleton.2 (by dsimp only; bv_omega))]
      exact zero _ (by omega)
  rw [show r 2 - 240#64 = r 2 + 18446744073709551376#64 from BitVec.sub_eq_add_neg _ _] at front
  have area : Shown p.readable 1 (r 2 + 18446744073709551376#64, 1 + z) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  replace held : GoShortDigest.Stream .ripemd160 (Btcd.RiscV.storeLE 1 heap
      (r 2 + 18446744073709551376#64) 18446744073709551488#64) (r 2 + 18446744073709551488#64)
        msg := by
    rw [show r 2 - 128#64 = r 2 + 18446744073709551488#64 from BitVec.sub_eq_add_neg _ _] at held
    exact held.changes (qs := [(r 2 - 240#64, 1)]) (by region) (by region)
  rv_run code
  rw [GoDigest.rest_word _ (by omega), toNat_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have count : 0#64 - (BitVec.ofNat 64 (msg.length % 64) + 18446744073709551496#64) =
        BitVec.ofNat 64 (1 + z) := by
      rw [split, GoDigest.padSize, ite_eq_right (by omega)]
      clear * - small h
      bv_omega
    rv_run code
    rv_go_call leads_write (n := 1 + z) (c := 64) (msg := msg) ‹_› keep
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, count, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      with q h₃ after ⟨a0, a1, a2, held⟩
    simp only [writes, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at after
    rw [front, show r 2 + 18446744073709551488#64 = r 2 - 128#64 from
      (BitVec.sub_eq_add_neg (r 2) 128#64).symm] at held
    refine .done ⟨rfl, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, held⟩
    all_goals dsimp only
    all_goals rv_fact
  · have count : 0#64 - (BitVec.ofNat 64 (msg.length % 64) + 18446744073709551560#64) =
        BitVec.ofNat 64 (1 + z) := by
      rw [split, GoDigest.padSize, ite_eq_left (by omega)]
      clear * - small h
      bv_omega
    rv_run code
    rv_go_call leads_write (n := 1 + z) (c := 64) (msg := msg) ‹_› keep
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, count, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      with q h₃ after ⟨a0, a1, a2, held⟩
    simp only [writes, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at after
    rw [front, show r 2 + 18446744073709551488#64 = r 2 - 128#64 from
      (BitVec.sub_eq_add_neg (r 2) 128#64).symm] at held
    rv_run code 272
    refine .done ⟨rfl, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, held⟩
    all_goals dsimp only
    all_goals rv_fact

/-- Sum writes the length to the array and adds it to the copy. -/
theorem leads_length (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SumCall p m r msg) (stage : SumFrame p m r u heap)
    (sum : readLE heap (r 2 - 136#64) 8 = BitVec.ofNat 64 msg.length) {z : Nat}
    (split : 1 + z = GoDigest.padSize msg.length)
    (held : GoShortDigest.Stream .ripemd160 heap (r 2 - 128#64)
      (msg ++ 128 :: List.replicate z 0)) :
    Leads p lib ⟨2842632#64, u, heap⟩ fun t => t.pc = 2842688#64 ∧
      SumFrame p m r t.regs t.mem ∧
        GoShortDigest.Stream .ripemd160 t.mem (r 2 - 128#64)
          (msg ++ Core.ShortHash.ripemd160.padding msg.length) := by
  obtain ⟨link, stack, args, guard, room, digest, dst, -, -, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, cap, changes⟩ := stage
  have code := prog.methods .ripemd160Sum
  have bound := GoDigest.padSize_bounds msg.length
  have flip (k : Word) : k + (r 2 + 18446744073709551376#64) =
      r 2 + (18446744073709551376#64 + k) := by
    rw [BitVec.add_comm, BitVec.add_assoc]
  rv_run code 302
  rv_run code
  rv_run code 302
  rv_run code
  iterate 7
    rv_run code 302
    swap
    · rw [flip]
      region
    simp only [flip, addLiterals] at prog code ⊢
    rv_run code
  generalize same : Btcd.RiscV.storeLE 1 _ _ _ = next at *
  have tail : slice next (r 2 + 18446744073709551376#64) 8 =
      (Sha256.word64Bytes (UInt64.ofNat (msg.length * 8))).reverse := by
    refine GoShortDigest.slice_bits rfl fun i lt => ?_
    rw [← same]
    interval_cases i <;>
      simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory, Nat.reduceMul]
    all_goals rfl
  have moved : Changes [(r 2 - 240#64, 8)] heap next := by
    rw [← same]
    region
  clear same
  replace held : GoShortDigest.Stream .ripemd160 next (r 2 + 18446744073709551488#64)
      (msg ++ 128 :: List.replicate z 0) := by
    rw [show r 2 - 128#64 = r 2 + 18446744073709551488#64 from BitVec.sub_eq_add_neg _ _] at held
    exact held.changes moved (by region)
  have area : Shown p.readable 1 (r 2 + 18446744073709551376#64, 8) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  have enough : (msg ++ 128 :: List.replicate z 0).length + 8 < 2 ^ 63 := by
    rw [List.length_append, List.length_cons, List.length_replicate]
    omega
  rv_run code
  rv_go_call leads_write (n := 8) (c := 64) (msg := msg ++ 128 :: List.replicate z 0) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    with q h₃ after ⟨a0, a1, a2, held⟩
  simp only [writes, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at after
  have all : msg ++ 128 :: List.replicate z 0 ++ slice next (r 2 + 18446744073709551376#64) 8 =
      msg ++ Core.ShortHash.ripemd160.padding msg.length := by
    rw [tail, List.append_assoc, GoShortDigest.padding_parts split]
  rw [all, show r 2 + 18446744073709551488#64 = r 2 - 128#64 from
    (BitVec.sub_eq_add_neg (r 2) 128#64).symm] at held
  have used : readLE h₃ (r 2 - 40#64) 8 = 0#64 := by
    have used := held.used
    rw [List.length_append, Core.ShortHash.padding_length] at used
    rw [← used]
    congr 1
    bv_decide
  rv_run code 328
  refine .done ⟨rfl, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, held⟩
  all_goals dsimp only
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.GoRipemd160
