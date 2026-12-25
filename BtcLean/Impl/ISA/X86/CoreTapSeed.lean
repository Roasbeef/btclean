import BtcLean.Impl.ISA.X86.CoreTapDigest
import BtcLean.Impl.ISA.X86.HasherRoom
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The copy of a global hash context on x86-64

  Core's tagged hash functions copy a global context of 104 bytes to their
  frame in six vectors and one word. The loads are spread over the prologue.

  Checked claims:
  * The global context is loaded in readable pieces.
  * Stores to the frame leave each of its words unchanged.
-/

namespace BtcLean.Impl.ISA.X86.CoreTap

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Hasher

variable {R : Routine} {p : Permissions} {sp base : Word} {k : Nat}

/-- One piece of a context at a fixed distance from the code can be read. -/
theorem piece (h : Foreign R p sp (base + BitVec.ofNat 64 k) 104) (o n : Nat)
    (fits : o + n ≤ 104) : UserSpan p.readable (base + BitVec.ofNat 64 (k + o)) n := by
  have := h.field o n fits
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  exact this.1

/-- One word of it is apart from the stack of the function. -/
theorem word_ (h : Foreign R p sp (base + BitVec.ofNat 64 k) 104) (o : Nat)
    (fits : o + 8 ≤ 104) :
    DisjointRead (sp - BitVec.ofNat 64 4104) R.size (base + BitVec.ofNat 64 (k + o)) 8 := by
  have := h.field o 8 fits
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  exact Foreign.apart this

/-- Run the prologue and the copy of a global context up to the given
offset. The names are those of `x86_steps`, followed by the context as a caller
range at a fixed distance from the entry. -/
scoped macro "tap_steps " count:num code:ident ex:ident room:ident source:ident
    "[" facts:Lean.Parser.Tactic.simpLemma,* "]" joins:num* : tactic => `(tactic|
  (have v0 := piece $source 0 16 (by decide)
   have v1 := piece $source 16 16 (by decide)
   have v2 := piece $source 32 16 (by decide)
   have v3 := piece $source 48 16 (by decide)
   have v4 := piece $source 64 16 (by decide)
   have v5 := piece $source 80 16 (by decide)
   have v6 := piece $source 96 8 (by decide)
   have w0 := word_ $source 0 (by decide)
   have w1 := word_ $source 8 (by decide)
   have w2 := word_ $source 16 (by decide)
   have w3 := word_ $source 24 (by decide)
   have w4 := word_ $source 32 (by decide)
   have w5 := word_ $source 40 (by decide)
   have w6 := word_ $source 48 (by decide)
   have w7 := word_ $source 56 (by decide)
   have w8 := word_ $source 64 (by decide)
   have w9 := word_ $source 72 (by decide)
   have w10 := word_ $source 80 (by decide)
   have w11 := word_ $source 88 (by decide)
   have w12 := word_ $source 96 (by decide)
   simp only [Nat.reduceAdd] at v0 v1 v2 v3 v4 v5 v6 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
   x86_steps $count $code $ex $room
     [$facts,*, StackReads.foreign w0, StackReads.foreign w1, StackReads.foreign w2,
     StackReads.foreign w3, StackReads.foreign w4, StackReads.foreign w5, StackReads.foreign w6,
     StackReads.foreign w7, StackReads.foreign w8, StackReads.foreign w9, StackReads.foreign w10,
     StackReads.foreign w11, StackReads.foreign w12, StackReads.foreignTop w0,
     StackReads.foreignTop w1, StackReads.foreignTop w2, StackReads.foreignTop w3,
     StackReads.foreignTop w4, StackReads.foreignTop w5, StackReads.foreignTop w6,
     StackReads.foreignTop w7, StackReads.foreignTop w8, StackReads.foreignTop w9,
     StackReads.foreignTop w10, StackReads.foreignTop w11, StackReads.foreignTop w12] $joins*))

/-- Take a state at a known offset of a routine apart. The first names are
the point, the environment, the state, the entry and the linked bytes. Then
come the registers, the flags, the memory, the stack pointer, the live
registers, the direction flag, the changes so far, the mapped code and the
access to it. -/
scoped macro "tap_open " h:ident env:ident t:ident base:ident image:ident " as " r:ident f:ident
    mem:ident top:ident kept:ident df:ident change:ident code:ident ex:ident : tactic =>
  `(tactic|
    (obtain ⟨pc, $r:ident, $f:ident, $mem:ident, seg⟩ := $t
     obtain ⟨at_, $top:ident, $kept:ident, tls, $df:ident, $change:ident⟩ := $h
     replace at_ : pc = _ := at_
     subst at_
     replace tls : seg = _ := tls
     subst tls
     replace $top : $r 4 = _ := $top
     replace $kept : ∀ j ∈ Eval.WitnessHash.saved, $r j = _ := $kept
     have $code:ident : BtcLean.Impl.Btcd.RiscV.Text.Mapped $base $image $mem :=
       Env.text $env |>.1
     have $ex:ident := Env.text $env |>.2))

end BtcLean.Impl.ISA.X86.CoreTap
