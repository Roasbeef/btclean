import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.X86.TaprootReady

/-!
  # Stores to the frame of a routine that has filled an object on x86-64

  The Taproot verifiers fill a closure on the heap, and then they write its
  address to a table in their frame. The later stores to the frame leave the
  closure alone.

  Checked claims:
  * A store to the frame keeps the known fields of an object of the routine.
  * Two moves of eight bytes describe one vector store to the frame.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {sp g o w w' base : Word} {depth cost top n : Nat}
  {I : Word → Prop} {start first m heap : Memory} {l known : Fields} {area : List (Nat × Nat)}
  {code : Array (BitVec 8)} {post : State → Prop}

/-- A vector store changes two words of the frame that have no known value. -/
theorem putPair {pc fs : Word} {r : Nat → Word} {f : Flags} (user : Canonical p)
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (linked : Linked p I start (base, code)) (off : Nat)
    (avoid : Avoid l [(off, 8)] top ∧ Avoid l [(off + 8, 8)] top)
    (fits : Within [(off, 8)] area ∧ Within [(off + 8, 8)] area)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + 16 ≤ top := by decide) :
    UserSpan p.writable (sp + word off) 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m (sp + word off) w)
        (sp + word (off + 8)) w', fs⟩ post := by
  have one := (h.save (w := w) off 8 avoid.1 fits.1 (by dsimp only; omega)
    (Scan.read_eight _ _ _)).forget (l' := l) fun _ => .tail _
  have two := (one.save (w := w') (off + 8) 8 avoid.2 fits.2 (by dsimp only; omega)
    (Scan.read_eight _ _ _)).forget (l' := l) fun _ => .tail _
  exact ⟨user.write (h.frame.held.high h.frame.held.write inner), run _ two (linked.now two.frame)⟩

/-- A store to the frame keeps the fields of an object. -/
theorem beside (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (own : GoOwned p H ⟨sp, depth, top⟩ I o n heap) (live : H.Grown 0 heap m)
    (fields : Holds m o known) (within : ∀ f ∈ known, f.1 + f.2.1 ≤ n) (off k : Nat)
    (inner : off + k ≤ top) :
    H.Grown 0 heap (storeLE k m (sp + word off) w) ∧
      Holds (storeLE k m (sp + word off) w) o known := by
  have step := h.stored (w := w) off k inner
  refine ⟨live.trans step.grown, fun f mem => ?_⟩
  exact (step.read (((own.after live).safe).field f.1 f.2.1 (within f mem))
    (((own.after live).parts (rs := [(off, k)]) h.frame (by simpa using inner)).field f.1 f.2.1
      (within f mem))).trans (fields f mem)

/-- A store to the frame that also keeps the fields of an object. -/
theorem putBeside {pc fs : Word} {r : Nat → Word} {f : Flags} (user : Canonical p)
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (own : GoOwned p H ⟨sp, depth, top⟩ I o n heap) (live : H.Grown 0 heap m)
    (fields : Holds m o known) (within : ∀ f ∈ known, f.1 + f.2.1 ≤ n)
    (linked : Linked p I start (base, code)) (off : Nat)
    (avoid : Avoid l [(off, 8)] top) (fits : Within [(off, 8)] area)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area
      ((off, 8, w) :: l) cost q → H.Grown 0 heap q → Holds q o known →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + 8 ≤ top := by decide) :
    UserSpan p.writable (sp + word off) 8 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 m (sp + word off) w, fs⟩ post := by
  have next := h.save (w := w) off 8 avoid fits inner (Scan.read_eight _ _ _)
  have kept := beside (w := w) h own live fields within off 8 inner
  exact ⟨user.write (h.frame.held.high h.frame.held.write inner),
    run _ next kept.1 kept.2 (linked.now next.frame)⟩

/-- A vector store to the frame that also keeps the fields of an object. -/
theorem pairBeside {pc fs : Word} {r : Nat → Word} {f : Flags} (user : Canonical p)
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (own : GoOwned p H ⟨sp, depth, top⟩ I o n heap) (live : H.Grown 0 heap m)
    (fields : Holds m o known) (within : ∀ f ∈ known, f.1 + f.2.1 ≤ n)
    (linked : Linked p I start (base, code)) (off : Nat)
    (avoid : Avoid l [(off, 8)] top ∧ Avoid l [(off + 8, 8)] top)
    (fits : Within [(off, 8)] area ∧ Within [(off + 8, 8)] area)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost q →
      H.Grown 0 heap q → Holds q o known → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + 16 ≤ top := by decide) :
    UserSpan p.writable (sp + word off) 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m (sp + word off) w)
        (sp + word (off + 8)) w', fs⟩ post := by
  have one := (h.save (w := w) off 8 avoid.1 fits.1 (by dsimp only; omega)
    (Scan.read_eight _ _ _)).forget (l' := l) fun _ => .tail _
  have first := beside (w := w) h own live fields within off 8 (by omega)
  have two := (one.save (w := w') (off + 8) 8 avoid.2 fits.2 (by dsimp only; omega)
    (Scan.read_eight _ _ _)).forget (l' := l) fun _ => .tail _
  have second := beside (w := w') one own first.1 first.2 within (off + 8) 8 (by omega)
  exact ⟨user.write (h.frame.held.high h.frame.held.write inner),
    run _ two second.1 second.2 (linked.now two.frame)⟩

end BtcLean.Impl.ISA.X86.Taproot
