import BtcLean.Impl.ISA.X86.GoRipemd160.SumPad

/-!
  # The Sum method of btcd's RIPEMD-160 digest on x86-64

  Checked claims:
  * `leads_sum`: Sum writes the hash of the message to the empty slice of the
    caller, and returns it with 20 bytes.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Core.ShortHash (chaining)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {msg : List UInt8}

set_option maxRecDepth 65536

private theorem kept_four (m : Memory) (a : Word) : slice m a 4 =
    Core.ShortHash.ripemd160.bytes (UInt32.ofBitVec ((readLE m a 4).setWidth 32)) := by
  refine Core.ShortHash.slice_word ?_ ?_ ?_ ?_ <;>
  · simp only [readLE, BitVec.add_zero, Core.ShortHash.stored, Core.ShortHash.order, id_eq]
    bv_decide

/-- The words of the state become the bytes of the hash. -/
theorem leads_state (call : SumCall p m r msg) (stage : SumFrame p m r u heap)
    (held : GoShortDigest.Stream .ripemd160 heap (r 4 - 136#64)
      (msg ++ Core.ShortHash.ripemd160.padding msg.length)) :
    Leads p lib ⟨7830030#64, u, g, heap, fs⟩ fun t => t.pc = 7830111#64 ∧ t.fsBase = fs ∧
      t.regs 3 = r 4 - 184#64 ∧ SumFrame p m r t.regs t.mem ∧
        slice t.mem (r 4 - 184#64) 20 = Ripemd160.ripemd160 msg := by
  obtain ⟨link, -, zeroLow, zeroHigh, stack, top, args, guard, room, digest, dst, -, -,
    stream, total, apart⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, size, cap, changes⟩ := stage
  have code := prog.methods .ripemd160Sum
  have used : readLE heap (r 4 - 48#64) 8 = 0#64 := by
    have used := held.used
    rw [List.length_append, Core.ShortHash.padding_length] at used
    rw [show r 4 - 48#64 = r 4 - 136#64 + 88#64 by bv_omega, used]
  have bytes : slice heap (r 4 - 136#64) 20 = Ripemd160.ripemd160 msg := by
    refine Eq.trans (Core.ShortHash.slice_digest (ctx := r 4 - 136#64) (m := heap) fun i lt => ?_)
      held.held.digest
    exact kept_four _ _
  x_run code
  x_run code
  refine leads_have (fun x => slice x (r 4 - 164#64) 20 = Ripemd160.ripemd160 msg) ?_ fun copy => ?_
  · rw [← bytes]
    refine copied_twenty ?_ ?_ ?_ <;>
      simp only [subLiteral, addLiterals, BitVec.add_assoc, readMemory]
  generalize same : Btcd.RiscV.storeLE 8 _ _ _ = next at *
  have moved : Changes [(r 4 - 184#64, 40)] heap next := by
    rw [← same]
    region
  clear same
  iterate 4 x_run code
  x_run code 383
  refine .done ⟨rfl, rfl, ?_, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals dsimp only
  rotate_left 9
  · rw [← copy]
    refine Core.Sha.slice_congr (copied_parts (k := 5) (by decide) (by decide : 4 ≤ 8)
      fun i lt => ?_)
    interval_cases i <;> simp only [Nat.reduceMul, BitVec.add_zero, subLiteral, addLiterals,
      BitVec.add_assoc, readMemory, BitVec.ushiftRight_zero, BtcLean.Impl.ISA.readLE_half]
  all_goals x_fact

/-- The state after the return. -/
abbrev Summed (m : Memory) (r : Nat → Word) (f : Flags) (fs : Word) (msg : List UInt8) :
    State → Prop :=
  Returned savedGo ⟨7829728#64, r, f, m, fs⟩ (sums r) fun q out =>
    q 0 = r 3 ∧ q 3 = 20#64 ∧ q 1 = 20#64 ∧ slice out (r 3) 20 = Ripemd160.ripemd160 msg

/-- The hash goes to the slice of the caller. -/
theorem leads_append (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : SumCall p m r msg) (stage : SumFrame p m r u heap)
    (u3 : u 3 = r 4 - 184#64)
    (bytes : slice heap (r 4 - 184#64) 20 = Ripemd160.ripemd160 msg) :
    Leads p lib ⟨7830111#64, u, g, heap, fs⟩ (Summed m r f fs msg) := by
  obtain ⟨link, -, zeroLow, zeroHigh, stack, top, args, guard, room, digest, dst, -, -,
    stream, total, apart⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, size, cap, changes⟩ := stage
  have code := prog.methods .ripemd160Sum
  x_run code
  x_run code
  x_call GoMove.leads_move prog.move (n := 20) with q h after moved
  x_run code
  x_return
  refine ⟨trivial, trivial, trivial, ?_⟩
  rw [show r 4 + 18446744073709551432#64 = r 4 - 184#64 from
    (BitVec.sub_eq_add_neg (r 4) 184#64).symm] at moved
  exact ((Core.Sha.slice_congr moved).trans
    (Core.Sha.slice_changes (qs := [(r 4 - 296#64, 8), (r 4 - 32#64, 24)]) (by region)
      (by region))).trans bytes

/-- Sum returns the hash of the message in the slice of the caller. -/
theorem leads_sum (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : SumCall p m r msg) :
    Leads p lib ⟨7829728#64, r, f, m, fs⟩ (Summed m r f fs msg) := by
  obtain ⟨z, split⟩ := Nat.exists_eq_add_of_le (GoDigest.padSize_bounds msg.length).1
  refine (leads_mark prog keep call split.symm).bind
    fun ⟨_, u, g, h, _⟩ ⟨at_, base, one, sum, held⟩ => ?_
  dsimp only at at_ base one sum held
  subst at_ base
  refine (leads_length keep call one sum split.symm held).bind
    fun ⟨_, u, g, h, _⟩ ⟨at_, base, two, held⟩ => ?_
  dsimp only at at_ base two held
  subst at_ base
  refine (leads_state call two held).bind
    fun ⟨_, u, g, h, _⟩ ⟨at_, base, u3, three, bytes⟩ => ?_
  dsimp only at at_ base u3 three bytes
  subst at_ base
  exact leads_append keep call three u3 bytes

end BtcLean.Impl.ISA.X86.GoRipemd160
