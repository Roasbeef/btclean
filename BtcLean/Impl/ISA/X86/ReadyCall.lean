import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.X86.TaprootReady

/-!
  # Calls from a routine with a known frame on x86-64

  A CALL stores the return address below the frame of its caller. The callee
  opens its own frame below that word. The proofs of the Taproot verifier use
  the same steps for each routine: open the frame, enter a library function,
  take its reply, and return.

  Checked claims:
  * The frame of the callee contains the return address and the stack that the
    caller lends.
  * The reply of a library function keeps the known words of the frame outside
    its argument slots.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {S sp g a b link : Word} {D T depth cost more top n k : Nat}
  {I : Word → Prop} {start first m : Memory} {l : Fields} {s t : State} {area : List (Nat × Nat)}

/-- The routine opens a frame of `k` bytes, with the return address in its
highest word. -/
theorem opened (call : Calls b link S g s)
    (h : GoLocals writerAssert p H ⟨S, D, T⟩ g I start first area l cost s.mem) (k : Nat)
    (deep : 8 ≤ k ∧ k ≤ D) (even : k % 8 = 0) :
    GoLocals writerAssert p H ⟨S - word k, D - k, k + T⟩ g I start first (lowered k area)
      ((k - 8, 8, link) :: Fields.lowered k l) cost s.mem := by
  have low : GoLocals writerAssert p H ⟨S - word k, D - k, k + T⟩ g I start first (lowered k area)
      (Fields.lowered k l) cost s.mem := h.deeper (k := k) deep.2 even
  have at_ : S - word k + word (k - 8) = S - 8 := by
    have split : word k = word (k - 8) + 8 := by
      rw [show (8 : Word) = word 8 from rfl, word, word, word, ← BitVec.ofNat_add,
        Nat.sub_add_cancel deep.1]
    rw [split]
    bv_decide
  exact {
    low with
    holds := fun f mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · dsimp only
        rw [at_]
        exact call.link
      exact low.holds f mem
    inside := fun f mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · change k - 8 + 8 ≤ k + T
        omega
      exact low.inside f mem }

/-- After the return the caller has its own frame again. -/
theorem closed (h : GoLocals writerAssert p H ⟨S - word k, D - k, k + T⟩ g I start first
      (lowered k area) l cost m) (f : GoFrame p H ⟨S, D, T⟩ g I start first) (deep : k ≤ D) :
    GoLocals writerAssert p H ⟨S, D, T⟩ g I start first area [] cost m :=
  (h.forget (List.forall_mem_nil _)).higher (k := k) (a := ⟨S, D, T⟩) (l := []) f deep

namespace ReadyIn

/-- The library function returned to the routine. -/
theorem reply (h : ReadyIn top area p H sp g depth I start first (Calls a b sp g) l cost s)
    (deep : 8 ≤ depth) (back : Back s t)
    (effect : GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, n)] more s.mem t.mem)
    (avoid : Avoid l [(0, n)] top) (within : Within [(0, n)] area) (inner : n ≤ top) :
    ReadyIn top area p H sp g depth I start first (Runs b sp g) l (cost + more) t :=
  ⟨h.run.back back, h.locals.step (os := []) (rs := [(0, n)])
    (h.run.effect (qs := []) h.locals.frame deep effect) (fun _ no => by cases no) avoid within
    (by simpa using inner)⟩

/-- The routine forgets some of the known words. -/
theorem forget {l' : Fields} {c : State → Prop}
    (h : ReadyIn top area p H sp g depth I start first c l cost s) (sub : ∀ q ∈ l', q ∈ l) :
    ReadyIn top area p H sp g depth I start first c l' cost s :=
  { h with locals := h.locals.forget sub }

/-- A larger cost is also a bound. -/
theorem weaken {c : State → Prop} (h : ReadyIn top area p H sp g depth I start first c l cost s)
    (le : cost ≤ more) : ReadyIn top area p H sp g depth I start first c l more s :=
  { h with locals := h.locals.weaken le }

end ReadyIn

end BtcLean.Impl.ISA.X86.Taproot
