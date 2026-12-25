import BtcLean.Impl.ISA.RV64.BuildWitnessNestedCall
import BtcLean.Impl.ISA.RV64.CanonicalPushReturn

/-!
# btcd's buildWitnessProgram builds the push of a nested program on RV64

The output script is a P2SH script, and the input script has only pushes. The last push
is a witness program. It can be anywhere in the input script.

Checked claim:

* `pushes_nested`: the function calls `canonicalDataPushScript`, which calls the runtime
  three times and returns the shortest push of the program. The function still has its
  saved words, and all protected bytes outside its stack area keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core.Heap (Preserved of_framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.FinalToken (last)
open BtcLean.Impl.ISA.RV64.CanonicalPush (Room framed)

set_option maxRecDepth 32768

variable {p : Permissions} {R : Word → Prop} {respond : State → Option State}
  {sp vm ptr cap ra bit q g c : Word} {bytes sig redeem program : List UInt8} {ver : Nat}
  {s t : State}

/-- What the function has when `canonicalDataPushScript` returns the push of `redeem`. The
last push starts at `q`, and its slice has the capacity `c`. -/
def Pushed (p : Permissions) (R : Word → Prop) (sp vm ptr cap ra bit g q c : Word)
    (sig redeem : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = btcdRV64BuildWitnessProgramBase + 298 ∧ t.regs 2 = sp ∧ t.regs 27 = g ∧
  t.regs 11 = word (redeem.length + 1) ∧ t.regs 13 = 0 ∧
  Room p (framed (helperLive R sp) (pushFrame sp)) (pushFrame sp) (t.regs 10)
    (redeem.length + 1) ∧
  (∀ i (hi : i < (UInt8.ofNat redeem.length :: redeem).length),
    t.mem (t.regs 10 + word i) = (UInt8.ofNat redeem.length :: redeem)[i].toBitVec) ∧
  Preserved R (lowest sp) 505 m t.mem ∧
  readLE t.mem (sp + 88) 8 = readLE m (sp + 88) 8 ∧
  Kept t.mem sp vm ptr (word sig.length) cap ra bit ∧ Redeem t.mem sp q (word redeem.length) c

/-- `buildWitnessProgram` builds the shortest push of the last push of the input script, if
this is a witness program. -/
theorem pushes_nested (pc : s.pc = btcdRV64BuildWitnessProgramBase) (stack : s.regs 2 = sp + 88)
    (size : s.regs 12 = word sig.length) (len : s.regs 15 = word bytes.length)
    (witness : s.regs 17 = s.regs 17 &&& 1) (bound : bytes.length < 2 ^ 64)
    (hash : Script.witnessProgram? bytes = none) (pushes : Script.isPushOnly sig = true)
    (some' : sig ≠ []) (final : (last sig).data = redeem)
    (found : Script.witnessProgram? redeem = some (ver, program)) (code : Methods p s.mem)
    (access : RedeemAccess p s.mem sp (s.regs 27) (s.regs 11) (s.regs 13) sig)
    (nested : NestedCode p R sp s.mem) (marker : DataAccess p.readable (s.regs 10 + 82) 1)
    (safe : DisjointRead (lowest sp) 505 (s.regs 10 + 82) 1)
    (marked : readLE s.mem (s.regs 10 + 82) 1 = 1)
    (script : Span p.readable (s.regs 14) bytes.length)
    (outside : DisjointRead sp 153 (s.regs 14) bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (s.regs 14 + word i) = bytes[i].toBitVec)
    (given : Span R (s.regs 11) sig.length)
    (runtime : ∀ k, k + redeem.length ≤ sig.length → redeem = (sig.drop k).take redeem.length →
      CanonicalPush.Runtime p (helperLive R sp) respond (pushFrame sp) (s.regs 27)
        (s.regs 11 + word k) redeem.length s) :
    ∃ t k c, (k + redeem.length ≤ sig.length ∧ redeem = (sig.drop k).take redeem.length) ∧
      (redeem.length ≤ c.toNat ∧ c.toNat < 2 ^ 63) ∧
      CanonicalPush.Via p respond (pushFrame sp) (s.regs 27) (s.regs 11 + word k)
        redeem.length s t ∧
      Pushed p R sp (s.regs 10) (s.regs 11) (s.regs 13) (s.regs 1) (s.regs 17) (s.regs 27)
        (s.regs 11 + word k) c sig redeem s.mem t := by
  subst final
  have few := Program.size found
  obtain ⟨u, first, heap, opening, outer, here, no⟩ :=
    enter pc stack size len witness bound hash code access script outside contents
  have now := code.after access.write opening
  have env := access.after opening
  have mark : readLE u.mem (s.regs 10 + 82) 1 = 1 := by
    rw [low_framed here.framed _ _ safe, opening _ _ safe]
    exact marked
  obtain ⟨v, one, at₁, yes⟩ := here.scan no now env marker mark some' pushes
  obtain ⟨x, two, at₂, slice⟩ := at₁.take yes now env some' pushes
  have ⟨_, bounds, limit, place⟩ := slice
  obtain ⟨k, from', inside, bytes'⟩ := place fun none => by
    rw [none] at few
    exact absurd few.1 (by decide)
  obtain ⟨y, three, pc₃, link₃, top₃, g₃, x0, x1, framed, kept, held⟩ :=
    at₂.asks slice found now env
  rw [from'] at x0 held
  generalize x.regs 12 = c at bounds limit held
  have trace := first.trans (one.trans (two.trans three))
  have whole := low_framed framed
  have deep := env.after whole
  have code₃ := (nested.after (of_framed opening)).after (of_framed whole)
  have top := pushFrame_top sp
  have low {a : Word} {n : Nat} (gap : DisjointRead (lowest sp) 505 a n) :
      DisjointRead (pushFrame sp) 104 a n := gap.storeField 280 104 (by decide)
  obtain ⟨t, via, pc₄, top₄, g₄, count, nil, room, copy, same, link⟩ :=
    CanonicalPush.returns_push (Q := helperLive R sp) (b := pushFrame sp) (g := s.regs 27)
      (src := s.regs 11 + word k) (bytes := (last sig).data) (respond := respond) pc₃
      (top₃.trans top.symm) (by rw [link₃]; decide +kernel) x0 x1 g₃ (by omega) code₃.push
      (deep.read.field 280 104 (by decide)) (deep.write.field 280 104 (by decide))
      (by
        have := deep.aligned
        rw [pushFrame, BitVec.toNat_add, show (280 : Word).toNat = 280 from rfl]
        omega) deep.guard
      (by
        have := deep.deep (off := 352) (by decide)
        rwa [(lowest_at sp).1, ← top] at this)
      (deep.script.field k _ inside) ((given.field k _ inside).mono fun _ => .inl)
      ((low deep.tables.1).field k _ inside)
      (by
        intro i lt
        have at_ := deep.contents (k + i) (by omega)
        have same : (last sig).data[i] = sig[k + i] := by
          rw [List.getElem_of_eq bytes', List.getElem_take, List.getElem_drop]
        rw [same, ← at_]
        refine congrArg _ ?_
        rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add])
      ((runtime k inside bytes').after trace)
  have fourth : Preserved R (lowest sp) 505 y.mem t.mem := fun a n alive gap =>
    same a n (alive.mono fun _ => .inl) (low gap)
  have high := High.pushed (RedeemAccess.own deep.write).1 same link
  refine ⟨t, k, c, ⟨inside, bytes'⟩, ⟨bounds, limit⟩, via.prepend trace, pc₄.trans link₃,
    top₄.trans top, g₄, count, nil, room, copy,
    (of_framed opening).trans ((of_framed whole).trans fourth), ?_, kept.high high,
    held.high high⟩
  refine (high.2 88 8 (by decide) (by decide)).trans ((framed _ _ ?_).trans outer)
  have far : DisjointRead (lowest sp + 0#64) 416 (lowest sp + 440) 8 :=
    DisjointRead.atOffsets _ (by decide)
  rwa [BitVec.add_zero, show lowest sp + 440 = sp + 88 by
    conv_rhs => rw [← (lowest_at sp).1]
    rw [BitVec.add_assoc]; rfl] at far

end BtcLean.Impl.ISA.RV64.BuildWitness
