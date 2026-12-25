import BtcLean.Impl.ISA.X86.BuildWitnessNestedCall
import BtcLean.Impl.ISA.X86.CanonicalPushReturn

/-!
  # btcd's buildWitnessProgram builds the push of a nested program on x86-64

  The locking script is a P2SH script, and the input script has only pushes. The last
  push is a witness program. It can be anywhere in the input script.

  Checked claims:
  * The helper calls canonicalDataPushScript, which calls the runtime three times and
    returns the canonical push of the program.
  * The helper still has its saved words, and all protected bytes outside its stack
    area keep their values.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (Preserved of_framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CanonicalPush (Room framed)

set_option maxRecDepth 32768

variable {p : Permissions} {R : Word → Prop} {respond : State → Option State}
  {sp vm data ptr cap ra bp w g fs : Word} {bytes sig redeem program : List UInt8} {ver : Nat}
  {s t : State}

/-- What the helper has when canonicalDataPushScript returns the push of `redeem`. The
last push starts at `q`, and its slice has the capacity `c`. -/
def Pushed (p : Permissions) (R : Word → Prop) (sp vm ptr cap bp ra w q c : Word)
    (sig redeem : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = btcdAMD64BuildWitnessProgramBase + 372 ∧ t.regs 4 = frame sp + 8 ∧
  t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 3 = word (redeem.length + 1) ∧ t.regs 7 = 0 ∧
  Room p (framed (helperLive R sp) (pushFrame sp)) (pushFrame sp) (t.regs 0)
    (redeem.length + 1) ∧
  (∀ i (hi : i < (UInt8.ofNat redeem.length :: redeem).length),
    t.mem (t.regs 0 + word i) = (UInt8.ofNat redeem.length :: redeem)[i].toBitVec) ∧
  Preserved R (lowest sp) 457 m t.mem ∧ Kept t.mem sp vm ptr (word sig.length) cap bp ra w ∧
  Redeem t.mem sp q (word redeem.length) c

/-- buildWitnessProgram builds the canonical push of the last push of the input script,
if this is a witness program. -/
theorem pushes_nested (pc : s.pc = btcdAMD64BuildWitnessProgramBase) (stack : s.regs 4 = sp)
    (dest : readLE s.mem sp 8 = ra)
    (engine : s.regs 0 = vm) (start : s.regs 3 = ptr) (size : s.regs 1 = word sig.length)
    (most : s.regs 7 = cap) (lock : s.regs 6 = data) (len : s.regs 8 = word bytes.length)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (bound : bytes.length < 2 ^ 64) (hash : Script.witnessProgram? bytes = none)
    (some' : sig ≠ []) (pushes : Script.isPushOnly sig = true)
    (last : (FinalData.last sig).data = redeem)
    (found : Script.witnessProgram? redeem = some (ver, program))
    (code : Methods p s.mem) (access : RedeemAccess p s.mem sp (s.regs 14) ptr cap sig)
    (nested : NestedCode p R sp s.mem)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (safe : DisjointRead (lowest sp) 457 (vm + 82) 1) (marker : UserSpan p.readable (vm + 82) 1)
    (marked : readLE s.mem (vm + 82) 1 = 1)
    (script : UserSpan p.readable data bytes.length)
    (outside : DisjointRead (frame sp) 161 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (data + word i) = bytes[i].toBitVec)
    (given : Span R ptr sig.length)
    (runtime : ∀ k, k + redeem.length ≤ sig.length → redeem = (sig.drop k).take redeem.length →
      CanonicalPush.Runtime p (helperLive R sp) respond (pushFrame sp) (s.regs 14) s.fsBase
        (ptr + word k) redeem.length s) :
    ∃ t k c, (k + redeem.length ≤ sig.length ∧ redeem = (sig.drop k).take redeem.length) ∧
      (redeem.length ≤ c.toNat ∧ c.toNat < 2 ^ 63) ∧
      CanonicalPush.Via p respond (pushFrame sp) (s.regs 14) s.fsBase (ptr + word k)
        redeem.length s t ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
      Pushed p R sp vm ptr cap (s.regs 5) ra (((s.regs 10).truncate 8).zeroExtend 64)
        (ptr + word k) c sig redeem s.mem t := by
  subst last
  have few := Program.size found
  obtain ⟨_, u, first, heap, opening, here, no, mark⟩ := enter pc stack dest engine start size most
    lock len lo hi bound hash code access read write safe marked script outside contents
  have now := code.after access.write opening
  have env := access.after opening
  obtain ⟨_, v, one, at₁, yes⟩ := here.scan no now env read write marker mark some' pushes
  obtain ⟨_, x, two, at₂, slice⟩ := at₁.take yes now env read write some' pushes
  have ⟨_, bounds, limit, place⟩ := slice
  obtain ⟨k, from', inside, bytes'⟩ := place fun none => by
    rw [none] at few
    exact absurd few.1 (by decide)
  obtain ⟨_, y, three, pc₃, top₃, g₃, fs₃, l₃, h₃, x0, x3, link₃, framed, kept, held⟩ :=
    at₂.asks slice found now env read write
  rw [from'] at x0 held
  generalize x.regs 1 = c at bounds limit held
  have trace := first.trans (one.trans (two.trans three))
  have deep := env.after framed
  have code₃ := (nested.after (of_framed opening)).after (of_framed framed)
  have top := pushFrame_top sp
  have low {a : Word} {n : Nat} (gap : DisjointRead (lowest sp) 457 a n) :
      DisjointRead (pushFrame sp) 104 a n := gap.storeField 216 104 (by decide)
  obtain ⟨t, via, pc₄, top₄, bp₄, g₄, fs₄, l₄, h₄, count, nil, room, copy, same⟩ :=
    CanonicalPush.returns_push (Q := helperLive R sp) (b := pushFrame sp) (g := s.regs 14)
      (fs := s.fsBase) (src := ptr + word k) (ra := btcdAMD64BuildWitnessProgramBase + 372)
      (bytes := (FinalData.last sig).data) (respond := respond) pc₃ (top₃.trans top.symm)
      (by rw [top]; exact link₃) (by decide) x0 x3 g₃ fs₃ l₃ h₃ (by omega) code₃.push
      (deep.read.field 216 104 (by decide)) (deep.write.field 216 104 (by decide)) deep.guard
      (by
        have := deep.deep (off := 296) (by decide)
        rwa [(lowest_at sp).2.1, ← top] at this)
      (deep.script.field k _ inside) ((given.field k _ inside).mono fun _ => .inl)
      ((low deep.tables.1).field k _ inside)
      (by
        intro i lt
        have at_ := deep.contents (k + i) (by omega)
        have same : (FinalData.last sig).data[i] = sig[k + i] := by
          rw [List.getElem_of_eq bytes', List.getElem_take, List.getElem_drop]
        rw [same, ← at_]
        refine congrArg _ ?_
        rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add])
      ((runtime k inside bytes').after trace)
  have fourth : Preserved R (lowest sp) 457 y.mem t.mem := fun a n alive gap =>
    same a n (alive.mono fun _ => .inl) (low gap)
  have high := High.pushed (by have := write.1; omega) same
  exact ⟨t, k, c, ⟨inside, bytes'⟩, ⟨bounds, limit⟩, via.prepend trace, g₄, fs₄, pc₄,
    top₄.trans (by rw [← top, BitVec.add_assoc]; rfl), l₄, h₄, count, nil, room, copy,
    (of_framed opening).trans ((of_framed framed).trans fourth), kept.high high, held.high high⟩

end BtcLean.Impl.ISA.X86.BuildWitness
