import BtcLean.Impl.ISA.X86.LoopArrival

/-!
  # The heap and the stack for Execute with more inputs on x86-64

  NewEngine can call other functions after it made the engine. Execute then also
  reads the objects that these functions made.

  Checked claims:
  * If the rest of NewEngine changes only a part of the engine, then the heap
    and the stack are still ready for Execute. Bytes that no older object used
    can be more inputs.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea}
  {g vm pair main alt o : Word} {I J : Word → Prop} {m heap : Memory}
  {rs : List (Word × Nat)} {n cost : Nat}

/-- An older object keeps its owner, and it holds none of the new inputs. -/
theorem owned_lent (h : GoOwned p H a I o n m) (grown : H.Grown cost m heap)
    (free : ∀ x, J x → I x ∨ ¬H.live m x) : GoOwned p H a (fun x => I x ∨ J x) o n heap :=
  { h.after grown with
    apart := fun x mem => (mem.elim .inl (free x)).elim (h.apart x) fun free => by
      by_contra! inside
      have busy := (h.safe.2 _ inside).live
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at busy
      exact free busy }

/-- The heap and the stack stay ready for Execute, with the bytes of `J` as more inputs. -/
theorem Arrival.lend (h : Arrival p H a g I vm pair main alt m)
    (e : GoEffect p C H a.sp rs cost m heap) (spare : ∀ x, I x → Outside rs x)
    (used : ∀ x, J x → H.live heap x) (free : ∀ x, J x → I x ∨ ¬H.live m x) :
    Arrival p H a g (fun x => I x ∨ J x) vm pair main alt heap := by
  have F := h.frame
  exact ⟨(F.after e spare).rebase.protect
      (fun x mem => (free x mem).elim (F.off x) (F.used.free_off F.held))
      fun x mem => (free x mem).elim (fun old => (F.safe x old).grown e.grown) fun free =>
        GoHeap.fresh_safe F.used.whole free (used x mem),
    owned_lent h.engine e.grown free, owned_lent h.list e.grown free,
    owned_lent h.items e.grown free, owned_lent h.others e.grown free⟩

end BtcLean.Impl.ISA.X86.Loop
