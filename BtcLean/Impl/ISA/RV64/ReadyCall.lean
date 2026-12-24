import BtcLean.Impl.ISA.RV64.TaprootReady

/-!
  # Calls from a routine with a known frame on RV64

  A Go routine on RV64 stores its return address at the lowest word of its
  frame and leaves the words above it to its callees. The proofs of the
  Taproot verifier use the same steps for each routine: store the return
  address, enter a library function, take its reply, and load the return
  address again.

  Checked claims:
  * The entry condition of a library function follows from the frame.
  * The reply keeps the known words of the frame outside its argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a b w link : Word}
  {depth cost more top slots n e : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
  {s t : State} {area : List (Nat × Nat)} {code : Array (BitVec 8)} {post : State → Prop}

/-- The prologue stores the return address at the stack pointer. -/
theorem linkPut {pc : Word} {r : Nat → Word}
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (linked : Linked p I start (a, code)) (avoid : Avoid l [(0, 8)] top)
    (fits : Within [(0, 8)] area) (inner : 8 ≤ top)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area
      ((0, 8, w) :: l) cost q → Text.Mapped a code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable sp 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m sp w⟩ post := by
  have done := put (w := w) h linked 0 8 avoid fits ⟨by simpa [word] using inner, rfl, rfl⟩
    (fun _ => Scan.read_eight _ _ _) run inner
  rwa [show sp + word 0 = sp from BitVec.add_zero _] at done

namespace ReadyIn

/-- The epilogue loads the return address. -/
theorem linkGet (h : ReadyIn top area p H sp g depth I start first b l cost s)
    (at_ : (0, 8, link) ∈ l) (inner : 8 ≤ top) :
    DataAccess p.readable sp 8 ∧ readLE s.mem sp 8 = link := by
  have zero : sp + word 0 = sp := BitVec.add_zero _
  have known := h.know (0, 8, _) at_
  have got := h.get (q := word 0) (k := 8) ⟨by simpa [word] using inner, rfl, rfl⟩
  dsimp only at known
  rw [zero] at known got
  exact ⟨got, known⟩

/-- The routine is at the entry of a library function. -/
theorem enter (h : ReadyIn top area p H sp g depth I start first b l cost s)
    (linked : Linked p I start (b, code)) (ret : s.regs 1 = a) (even : a &&& ~~~1 = a)
    (deep : e ≤ depth) (fits : slots ≤ top) : GoEnter p H e slots b code I start s :=
  ⟨h.pc, linked.now h.locals.frame, by rw [ret]; exact even, by
    rw [h.stack, h.thread]
    exact h.locals.frame.enter deep fits⟩

/-- The library function returned to the routine. -/
theorem reply (h : ReadyIn top area p H sp g depth I start first b l cost s) (ret : s.regs 1 = a)
    (back : Back s t)
    (effect : GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, n)] more s.mem t.mem)
    (avoid : Avoid l [(8, n)] top) (within : Within [(8, n)] area) (inner : 8 + n ≤ top) :
    ReadyIn top area p H sp g depth I start first a l (cost + more) t := by
  refine ⟨back.1.trans ret, back.2.1.trans h.stack, back.2.2.trans h.thread, ?_⟩
  rw [h.stack] at effect
  exact h.locals.step (os := []) (rs := [(8, n)]) effect (fun _ no => by cases no) avoid within
    (by simpa using inner)

/-- The routine forgets some of the known words. -/
theorem forget {l' : Fields} (h : ReadyIn top area p H sp g depth I start first b l cost s)
    (sub : ∀ q ∈ l', q ∈ l) : ReadyIn top area p H sp g depth I start first b l' cost s :=
  { h with locals := h.locals.forget sub }

/-- A larger cost is also a bound. -/
theorem weaken (h : ReadyIn top area p H sp g depth I start first b l cost s)
    (le : cost ≤ more) : ReadyIn top area p H sp g depth I start first b l more s :=
  { h with locals := h.locals.weaken le }

end ReadyIn

end BtcLean.Impl.ISA.RV64.Taproot
