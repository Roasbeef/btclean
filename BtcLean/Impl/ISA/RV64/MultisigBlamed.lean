import BtcLean.Impl.ISA.RV64.MultisigBlame
import BtcLean.Impl.ISA.RV64.MultisigFailed
import BtcLean.Impl.ISA.RV64.MultisigTable
import BtcLean.Impl.ISA.RV64.OpCheckSigPops

/-!
  # btcd's RV64 opcodeCheckMultiSig returns an error

  An error of the opcode itself needs one call of the runtime. An error of a
  callee is already an interface value.

  Checked claims:
  * From each place that makes or hands on an error the opcode returns to its
    caller with an error that is not nil.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp at_ link : Word} {depth : Nat} {c : Call} {cur : SigParse.Cursor} {e d ops cost x : Nat}
  {script : List UInt8} {start m : Memory} {r : Nat → Word} {w : List (Nat × Word)}

/-- The opcode makes a script error and returns it. -/
theorem Paused.blame (h : Paused p H I sp depth c start d ops cost w m)
    (env : Base p I c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (boxes : Boxes p lib H) (site : Blames at_ link) (stack : r 2 = sp) (thread : r 27 = c.thread)
    (back : w.lookup 0 = some c.back) (outer : w.lookup 600 = some c.outer)
    (room : cost + H.charge 24 ≤ H.room start) :
    Served p lib (Failed p H I sp depth c start (cost + H.charge 24))
      ⟨btcdRV64OpCheckMultiSigBase + at_, r, m⟩ := by
  refine .block (site.raises (r := r) (env.seat h.frame frame) stack)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, a1, b1, code, text, size, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 a1 b1 mem1
  obtain ⟨paused1, -⟩ := h.puts (n := 600) (q := [(0, c.back), (600, c.outer)]) frame mem1 rfl
    (by decide) (by simp only [List.map_cons, List.map_nil, back, outer]; rfl)
  refine paused1.box env frame boxes rfl pc1 link1 site.even sp1 (g1.trans thread) a1 b1 room
    fun r2 m2 sp2 g2 paused2 => ?_
  refine .block (OpCheckSig.returns_arrive (site.leaves (r := r2) (env.seat paused2.frame frame)
    sp2 (by simpa [word] using paused2.words.get (off := 0) rfl) frame.even))
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, some3, mem3⟩ => .done ?_
  dsimp only at pc3 sp3 g3 some3 mem3
  subst mem3
  exact ⟨pc3, sp3, g3.trans g2, paused2.words.get (off := 600) rfl, some3, paused2.frame,
    paused2.grown⟩

/-- The opcode returns the error of a callee. -/
theorem Paused.hand (h : Paused p H I sp depth c start d ops cost w m)
    (env : Base p I c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (site : Hands at_ x) (bad : r x ≠ 0) (stack : r 2 = sp) (thread : r 27 = c.thread)
    (back : w.lookup 0 = some c.back) (outer : w.lookup 600 = some c.outer) :
    Served p lib (Failed p H I sp depth c start cost)
      ⟨btcdRV64OpCheckMultiSigBase + at_, r, m⟩ := by
  refine .block (OpCheckSig.returns_arrive (site (r := r) (env.seat h.frame frame)
    stack (by simpa [word] using h.words.get back) frame.even))
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, a1, mem1⟩ => .done ?_
  dsimp only at pc1 sp1 g1 a1 mem1
  subst mem1
  exact ⟨pc1, sp1, g1.trans thread, h.words.get outer, fun zero => bad (a1.symm.trans zero),
    h.frame, h.grown⟩

end BtcLean.Impl.ISA.RV64.Multisig
