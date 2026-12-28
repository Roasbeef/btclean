import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # The return of a Go function that gives objects away on x86-64

  A function can put an object back into a pool. Then the runtime or another
  goroutine may use it, so nobody can rely on its bytes any more.

  Checked claims:

  * `Returned.gave`: a function that gives nothing away is a special case.
  * `Gave.returned`: a function that gave away no range is an ordinary one.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.X86.Go Wide

/-- The function entered in `s` has returned. It may have written the ranges
`rs`, given away the ranges `gs` and taken `cost` from the heap. -/
structure Gave (G : Program) (s : State) (rs gs : List (Word × Nat)) (cost : Nat)
    (out : (Nat → Word) → Memory → Prop) (t : State) : Prop where
  /-- The caller continues. -/
  at_ : t.pc = readLE s.mem (s.regs 4) 8
  /-- The return address is popped. -/
  top : t.regs 4 = s.regs 4 + 8#64
  /-- The frame pointer, the goroutine and the zero register are the same. -/
  same : Keeps savedGo t.regs s.regs
  /-- The direction flag is clear. -/
  forward : Forward t.regs
  /-- The thread base is the same. -/
  tls : t.fsBase = s.fsBase
  /-- Other bytes in use stay in use. -/
  live : ∀ x, G.heap.live s.mem x → Outside gs x → G.heap.live t.mem x
  /-- The heap has shrunk by at most the cost. -/
  room : G.heap.room s.mem ≤ G.heap.room t.mem + cost
  /-- The records are in order. -/
  tidy : G.tidy t.mem
  /-- All other bytes in use are unchanged. -/
  kept : ∀ x, G.heap.Safe (s.regs 4) s.mem x → Outside rs x → Outside gs x → t.mem x = s.mem x
  /-- The result. -/
  out : out t.regs t.mem

variable {G : Program} {s t : State} {rs gs : List (Word × Nat)} {cost : Nat}
  {out out' : (Nat → Word) → Memory → Prop}

/-- The result can also say what happened to the heap. -/
theorem Gave.told (h : Gave G s rs gs cost out t) :
    Gave G s rs gs cost (fun q heap => out q heap ∧
      G.heap.room s.mem ≤ G.heap.room heap + cost ∧
      ∀ x, G.heap.live s.mem x → Outside gs x → G.heap.live heap x) t :=
  { h with out := ⟨h.out, h.room, h.live⟩ }

/-- A weaker result. -/
theorem Gave.imp (h : Gave G s rs gs cost out t) (next : ∀ q heap, out q heap → out' q heap) :
    Gave G s rs gs cost out' t :=
  { h with out := next _ _ h.out }

/-- A function that gives nothing away. -/
theorem _root_.BtcLean.Impl.ISA.X86.Go.Returned.gave (h : Returned G s rs cost out t)
    (gs : List (Word × Nat)) : Gave G s rs gs cost out t :=
  { h with
    live := fun x live _ => h.live x live
    kept := fun x safe off _ => h.kept x safe off }

/-- What a function gives away, it may also write. -/
theorem Gave.narrow {ws : List (Word × Nat)} (h : Gave G s ws gs cost out t)
    (sub : ∀ x, Outside rs x → Outside gs x → Outside ws x) : Gave G s rs gs cost out t :=
  { h with kept := fun x safe one two => h.kept x safe (sub x one two) two }

/-- Without such ranges the function is an ordinary one. -/
theorem Gave.returned (h : Gave G s rs [] cost out t) : Returned G s rs cost out t :=
  { h with
    live := fun x live => h.live x live (outside_iff.mpr fun _ mem => nomatch mem)
    kept := fun x safe off => h.kept x safe off (outside_iff.mpr fun _ mem => nomatch mem) }

end BtcLean.Impl.ISA.X86.BtcdDecode
