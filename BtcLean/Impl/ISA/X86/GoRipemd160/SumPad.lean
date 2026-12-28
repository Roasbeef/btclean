import BtcLean.Impl.ISA.GoRipemdBytes
import BtcLean.Impl.ISA.X86.GoRipemd160.SumFrame
import BtcLean.Impl.ISA.X86.GoRipemd160.Write

/-!
  # The padding in btcd's RIPEMD-160 digest on x86-64

  Checked claims:
  * `leads_mark`: Sum copies the digest and adds the byte 0x80 and zeros to the
    copy.
  * `leads_length`: then it adds the length. The copy covers the padded message.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice slice_changes)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n k : Nat} {msg : List UInt8}

set_option maxRecDepth 65536

/-- Sum works on a copy of the digest. It adds the byte 0x80 and zeros. -/
theorem leads_mark (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : SumCall p m r msg) {z : Nat} (split : 1 + z = GoDigest.padSize msg.length) :
    Leads p lib ⟨7829728#64, r, f, m, fs⟩ fun t => t.pc = 7829959#64 ∧ t.fsBase = fs ∧
      SumFrame p m r t.regs t.mem ∧
        readLE t.mem (r 4 - 144#64) 8 = BitVec.ofNat 64 msg.length ∧
          GoShortDigest.Stream .ripemd160 t.mem (r 4 - 136#64)
            (msg ++ 128 :: List.replicate z 0) := by
  obtain ⟨link, df, zeroLow, zeroHigh, stack, top, args, guard, room, digest, dst, size, cap,
    stream, total, apart⟩ := call
  have code := prog.methods .ripemd160Sum
  have sum : readLE m (r 0 + 96#64) 8 = BitVec.ofNat 64 msg.length := stream.total
  have bound := GoDigest.padSize_bounds msg.length
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  x_run code
  rw [ite_eq_right (room.large (k := 160) (by decide) (by decide))]
  x_run code 169
  refine leads_have (fun x => ∀ j < 64, x (r 4 - 248#64 + BitVec.ofNat 64 j) = 0) ?_ fun zero => ?_
  · refine fun j lt => cleared_byte (k := 8) (fun i lt => ?_) lt
    interval_cases i <;> simp only [Nat.reduceMul, BitVec.add_zero, readMemory]
  x_run code 174
  refine leads_have (fun x => slice x (r 4 + 18446744073709551368#64) (1 + z) =
    128 :: List.replicate z 0) ?_ fun front => ?_
  · refine GoDigest.slice_front ?_ fun j lt => ?_
    · simp only [readMemory]
      rfl
    · refine Eq.trans ?_ (zero (1 + j) (by omega))
      rw [show r 4 + 18446744073709551368#64 = r 4 - 248#64 from
        (BitVec.sub_eq_add_neg (r 4) 248#64).symm]
      refine (Changes.store (.head []) (off := 0) (Nat.le_refl 1) (BitVec.add_zero _).symm _ _) _
        (List.forall_mem_singleton.2 ?_)
      dsimp only
      clear * - lt bound split
      bv_omega
  clear zero
  refine leads_have (fun x => GoShortDigest.Stream .ripemd160 x (r 4 + 18446744073709551480#64)
    msg) ?_ fun held => ?_
  · refine stream.copy (copied_bytes (k := 13) fun i lt => ?_)
    interval_cases i <;> simp only [Nat.reduceMul, BitVec.add_zero, addLiterals, BitVec.add_assoc,
      readMemory]
  x_run code
  have low := rest_low (n := msg.length) (by omega)
  have wide := rest_wide (n := msg.length) (by omega)
  simp only [low, wide]
  have area : Shown (reads p) 1 (r 4 + 18446744073709551368#64, 1 + z) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  refine leads_branch (fun h => ?_) fun h => ?_
  · have count : -(BitVec.ofNat 64 (msg.length % 64) + 18446744073709551496#64) =
        BitVec.ofNat 64 (1 + z) := by
      rw [split, GoDigest.padSize, ite_eq_right (by omega)]
      clear * - small h
      bv_omega
    x_run code
    x_call leads_write (n := 1 + z) (c := 64) (msg := msg) ‹_› keep
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, count, ?_, by omega, ?_,
        held.changes (qs := [(r 4 - 296#64, 8)]) (by region) (by simp only [↓readPut]; region),
        by omega, ?_, ?_⟩ with q h₃ after ⟨a0, a1, a2, held⟩
    simp only [written, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at after
    rw [(slice_changes (qs := [(r 4 - 296#64, 8)]) ?_ ?_).trans front] at held
    rotate_left
    · region
    · region
    refine .done ⟨rfl, rfl, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals dsimp only
    rotate_left 9
    · rw [BitVec.sub_eq_add_neg]
      exact held
    all_goals x_fact
  · have count : -(BitVec.ofNat 64 (msg.length % 64) + 18446744073709551560#64) =
        BitVec.ofNat 64 (1 + z) := by
      rw [split, GoDigest.padSize, ite_eq_left (by omega)]
      clear * - small h
      bv_omega
    x_run code
    x_call leads_write (n := 1 + z) (c := 64) (msg := msg) ‹_› keep
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, count, ?_, by omega, ?_,
        held.changes (qs := [(r 4 - 296#64, 8)]) (by region) (by simp only [↓readPut]; region),
        by omega, ?_, ?_⟩ with q h₃ after ⟨a0, a1, a2, held⟩
    simp only [written, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at after
    rw [(slice_changes (qs := [(r 4 - 296#64, 8)]) ?_ ?_).trans front] at held
    rotate_left
    · region
    · region
    x_run code 231
    refine .done ⟨rfl, rfl, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals dsimp only
    rotate_left 9
    · rw [BitVec.sub_eq_add_neg]
      exact held
    all_goals x_fact

private theorem kept_byte (x : Word) : BitVec.setWidth 64 (BitVec.setWidth 8
    (BitVec.setWidth 64 (BitVec.setWidth 8 x))) = BitVec.setWidth 64 (BitVec.setWidth 8 x) := by
  bv_decide

/-- Sum writes the length to the array and adds it to the copy. -/
theorem leads_length (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : SumCall p m r msg) (stage : SumFrame p m r u heap)
    (sum : readLE heap (r 4 - 144#64) 8 = BitVec.ofNat 64 msg.length) {z : Nat}
    (split : 1 + z = GoDigest.padSize msg.length)
    (held : GoShortDigest.Stream .ripemd160 heap (r 4 - 136#64)
      (msg ++ 128 :: List.replicate z 0)) :
    Leads p lib ⟨7829959#64, u, g, heap, fs⟩ fun t => t.pc = 7830030#64 ∧ t.fsBase = fs ∧
      SumFrame p m r t.regs t.mem ∧
        GoShortDigest.Stream .ripemd160 t.mem (r 4 - 136#64)
          (msg ++ Core.ShortHash.ripemd160.padding msg.length) := by
  obtain ⟨link, -, zeroLow, zeroHigh, stack, top, args, guard, room, digest, dst, -, -,
    stream, total, apart⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, size, cap, changes⟩ := stage
  have code := prog.methods .ripemd160Sum
  have bound := GoDigest.padSize_bounds msg.length
  x_run code
  iterate 7 x_run code
  x_run code 274
  generalize same : Btcd.RiscV.storeLE 1 _ _ _ = next at *
  have tail : slice next (r 4 + 18446744073709551368#64) 8 =
      (Sha256.word64Bytes (UInt64.ofNat (msg.length * 8))).reverse := by
    refine GoShortDigest.slice_bits rfl fun i lt => ?_
    rw [← same]
    interval_cases i <;>
      simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory, Nat.reduceMul,
        BitVec.ushiftRight_zero, kept_byte]
  have moved : Changes [(r 4 - 248#64, 8)] heap next := by
    rw [← same]
    region
  clear same
  replace held : GoShortDigest.Stream .ripemd160 next (r 4 + 18446744073709551480#64)
      (msg ++ 128 :: List.replicate z 0) := by
    rw [show r 4 - 136#64 = r 4 + 18446744073709551480#64 from BitVec.sub_eq_add_neg _ _] at held
    exact held.changes moved (by region)
  have area : Shown (reads p) 1 (r 4 + 18446744073709551368#64, 8) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  have enough : (msg ++ 128 :: List.replicate z 0).length + 8 < 2 ^ 63 := by
    rw [List.length_append, List.length_cons, List.length_replicate]
    omega
  x_run code
  x_call leads_write (n := 8) (c := 64) (msg := msg ++ 128 :: List.replicate z 0) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_,
      held.changes (qs := [(r 4 - 296#64, 8)]) (by region) (by simp only [↓readPut]; region),
      enough, ?_, ?_⟩ with q h₃ after ⟨a0, a1, a2, held⟩
  simp only [written, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at after
  rw [(slice_changes (qs := [(r 4 - 296#64, 8)]) ?_ ?_).trans tail] at held
  rotate_left
  · region
  · region
  have all : msg ++ 128 :: List.replicate z 0 ++
      (Sha256.word64Bytes (UInt64.ofNat (msg.length * 8))).reverse =
      msg ++ Core.ShortHash.ripemd160.padding msg.length := by
    rw [List.append_assoc, GoShortDigest.padding_parts split]
  rw [all, show r 4 + 18446744073709551480#64 = r 4 - 136#64 from
    (BitVec.sub_eq_add_neg (r 4) 136#64).symm] at held
  refine .done ⟨rfl, rfl, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, held⟩
  all_goals dsimp only
  all_goals x_fact

end BtcLean.Impl.ISA.X86.GoRipemd160
