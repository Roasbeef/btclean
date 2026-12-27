import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.GoShortened

/-!
  # What a Go routine hands to its callees on x86-64

  A callee can read the slices of its caller, the transaction that the caller
  received, and records in the frame of the caller.

  Checked claims:
  * Each of them is an input of the callee.
  * The transaction still has the same contents.
  * The return of a callee keeps the known words.
  * A shortened script is a slice of the routine.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend.TxRead (Spans)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g ret base tx x : Word}
  {depth d slots cost more off n : Nat} {I : Word → Prop} {start first m heap : Memory}
  {l : Fields} {u : State}

/-- A byte that the routine can read keeps its value. -/
theorem Kept.byte (h : Kept p H L sp g depth I start first l cost m)
    (read : Reads p H ⟨sp, depth, L.top⟩ first x) : m x = first x := by
  have one {P : Word → Prop} (holds : P x) : Span P x 1 :=
    ⟨by have := x.isLt; omega, fun i hi => by
      obtain rfl : i = 0 := by omega
      rwa [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x]⟩
  have same := h.same (Reads.source (one read)) 0 (by decide)
  rwa [show x + word 0 = x from BitVec.add_zero x] at same

/-- The transaction of the routine has the same slices. -/
theorem Kept.spans (h : Kept p H L sp g depth I start first l cost m)
    (spans : Spans (Reads p H ⟨sp, depth, L.top⟩ first) first tx) :
    Spans (Reads p H ⟨sp, depth, L.top⟩ m) m tx :=
  (spans.kept fun _ => h.byte).mono fun _ r => r.grown h.effect.grown

/-- A byte that the caller can read is one that the callee can read. -/
theorem Kept.lends (h : Kept p H L sp g depth I start first l cost u.mem)
    (at_ : Enters base ret sp g m u) (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + L.top)
    (read : Reads p H ⟨sp, depth, L.top⟩ u.mem x) : Reads p H ⟨u.regs 4, d, slots⟩ u.mem x := by
  rw [at_.1.stack]
  exact read.callee (k := 8) h.frame.held deep fits

/-- A record in the frame of the caller is a slice for the callee. The callee
uses the frame only below the offset `off`. -/
theorem Kept.lot (h : Kept p H L sp g depth I start first l cost u.mem)
    (at_ : Enters base ret sp g m u) (deep : 8 + d ≤ depth) (away : slots ≤ 8 + off)
    (fits : off + n ≤ L.top) : Source p H ⟨u.regs 4, d, slots⟩ u.mem (sp + word off) n := by
  have low := h.frame.held.deep
  have top := (h.frame.held.base h.frame.held.write).1
  dsimp only at low top
  have down : (sp - 8).toNat = sp.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have inner : (sp - 8 - word d).toNat = sp.toNat - 8 - d := by
    rw [StackArea.below_nat (by omega), down]
  rw [at_.1.stack]
  have slot := h.frame.slot fits
  refine ⟨h.frame.held.high h.frame.held.read fits, slot.mono fun _ s => s.deeper (by
    dsimp only; omega), slot.1, fun i hi => ?_⟩
  unfold StackArea.Off
  dsimp only
  rw [BitVec.toNat_sub, inner, BitVec.toNat_add, BitVec.toNat_add, word, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- The return of a callee that writes only the first bytes of the frame, apart
from the runtime. The routine starts anew at the entry of the callee. -/
theorem Kept.replied (h : Kept p H L sp g depth I start first l cost u.mem)
    (at_ : Enters base ret sp g m u) (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (u.regs 4) [(u.regs 4 + 8, n)] more u.mem heap)
    (avoid : Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    Kept p H L sp g depth I start first l (cost + more) heap := by
  have down : u.regs 4 = sp - word 8 := at_.1.stack
  have e := h.frame.lift (k := 8) (qs := [(sp, n)]) deep (down ▸ e) fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .inr ⟨_, .head _, by rw [← down, at_.up]; exact .refl _⟩
  refine h.step (rs := [(0, n)]) ?_ avoid (by simpa using .inl ((Nat.zero_add n).trans_le fits))
  simpa [word] using e

/-- The result of a callee that shortens a script of the routine. -/
theorem Shortened.source {src : Word} {code result : List UInt8} {cap : Nat} {r : Nat → Word}
    (h : Shortened p H src code result cap r m heap)
    (f : GoFrame p H ⟨sp, depth, L.top⟩ g I start m)
    (k : Kept p H L sp g depth I start m l cost heap)
    (script : Source p H ⟨sp, depth, L.top⟩ m src code.length) :
    Source p H ⟨sp, depth, L.top⟩ heap (r 0) result.length := by
  rcases h.place with ⟨rfl, r0, _⟩ | ⟨size, le, _, _, _, new⟩
  · rw [r0]
    exact k.source script
  exact Reads.source (by simpa using (Source.owned (new.owned f)).reads.field 0 _ (by omega))

/-- The result fits in its slice. -/
theorem Shortened.capacity {src : Word} {code result : List UInt8} {cap : Nat} {r : Nat → Word}
    (h : Shortened p H src code result cap r m heap) (fits : code.length ≤ cap)
    (limit : cap < 2 ^ 63) : ∃ n, r 1 = word n ∧ result.length ≤ n ∧ n < 2 ^ 63 := by
  rcases h.place with ⟨rfl, _, room⟩ | ⟨size, le, few, _, room, _⟩
  · exact ⟨cap, room, fits, limit⟩
  exact ⟨size, room, le, by omega⟩

/-- The length register does not exceed the capacity register. -/
theorem Shortened.enough {src : Word} {code result : List UInt8} {cap : Nat} {r : Nat → Word}
    (h : Shortened p H src code result cap r m heap) (fits : code.length ≤ cap)
    (limit : cap < 2 ^ 63) : (r 3).toNat ≤ (r 1).toNat ∧ (r 1).toNat < 2 ^ 63 := by
  obtain ⟨n, room, le, small⟩ := h.capacity fits limit
  rw [h.len, room, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86
