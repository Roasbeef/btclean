import BtcLean.Impl.ISA.RV64.BuildWitnessNative
import BtcLean.Impl.ISA.RV64.BuildWitnessNestedCall

/-!
# btcd's buildWitnessProgram stores a nested witness program on RV64

`canonicalDataPushScript` has returned the push of the redeem script.

Checked claim:

* `nested_store`: the function compares the push with the input script, and both are
  equal. It stores the version and the program in the engine and returns a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {R : Word → Prop} {sp vm ptr cap ra bit c : Word}
  {sig redeem program : List UInt8} {ver : Nat} {s : State}

/-- If the input script is the push that `canonicalDataPushScript` has returned, then the
function stores the witness program of the redeem script in the engine and returns a nil
error. -/
theorem nested_store (pc : s.pc = btcdRV64BuildWitnessProgramBase + 298)
    (top : s.regs 2 = sp) (nil : s.regs 13 = 0) (count : s.regs 11 = word sig.length)
    (kept : Kept s.mem sp vm ptr (word sig.length) cap ra bit)
    (held : Redeem s.mem sp (ptr + 1) (word redeem.length) c)
    (single : sig = UInt8.ofNat redeem.length :: redeem)
    (found : Script.witnessProgram? redeem = some (ver, program))
    (code : NestedCode p R sp s.mem) (read : Span p.readable sp 153)
    (write : Span p.writable sp 153) (aligned : sp.toNat % 8 = 0) (even : ra &&& ~~~1 = ra)
    (script : Span p.readable ptr sig.length) (outside : DisjointRead sp 153 ptr sig.length)
    (contents : ∀ i (hi : i < sig.length), s.mem (ptr + word i) = sig[i].toBitVec)
    (fresh : Span p.readable (s.regs 10) sig.length)
    (copy : ∀ i (hi : i < sig.length), s.mem (s.regs 10 + word i) = sig[i].toBitVec)
    (object : Span p.writable vm 440) (lined : vm.toNat % 8 = 0)
    (apart : DisjointRead vm 440 sp 153)
    (safe : DisjointRead vm 440 btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE s.mem btcdRV64Barrier 4 = 0)
    (clear : DisjointRead vm 440 btcdRV64Barrier 4)
    (alone : DisjointRead sp 153 btcdRV64Barrier 4) :
    Returns p s (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = s.regs 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      ∃ mid, Framed s.mem mid sp 153 ∧ readLE mid (sp + 88) 8 = readLE s.mem (sp + 88) 8 ∧
        t.mem = stored mid vm (word ver) (ptr + 3) (word program.length) (c + -2)) := by
  have few := Program.size found
  have total : sig.length = redeem.length + 1 := by rw [single]; simp
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc top nil count kept held code contents fresh copy off ⊢
  subst pc
  -- the comparison
  obtain ⟨⟨_, r₁, _⟩, one, rfl, link₁, top₁, g₁, x0, x1, x2, same₁⟩ :=
    callCompare code.build.1 code.build.2.1 code.toEqual.1 code.toEqual.2.1 read aligned top nil
      kept.2.2.1 kept.2.2.2.1 count
  dsimp only at link₁ top₁ g₁ x0 x1 x2 same₁
  obtain rfl := same₁.symm
  obtain ⟨_, ⟨_, r₂, _⟩, two, _, step, pc₂, top₂, g₂, same₂, -, same⟩ :=
    Execute.memEqualAny (r := r₁) (a := ptr) (b := r 10) (n := sig.length) code.equal.1
      code.equal.2.1 (by omega) script fresh code.scalar.2.1 code.scalar.1 x0 x1 x2
      (by rw [link₁]; decide +kernel)
  dsimp only at pc₂ top₂ g₂ same₂ same
  obtain rfl := same₂.symm
  rw [link₁] at pc₂
  subst pc₂
  have yes : r₂ 10 = 1 := same.mpr fun j lt => (contents j lt).trans (copy j lt).symm
  have nonnull : ptr + 1 ≠ 0 := by
    intro bad
    have low := script.1
    have := congrArg BitVec.toNat bad
    rw [BitVec.toNat_add] at this
    change (ptr.toNat + 1) % 2 ^ 64 = 0 at this
    omega
  -- the redeem script
  obtain ⟨⟨_, r₃, _⟩, three, rfl, link₃, top₃, g₃, y0, y1, y2, same₃⟩ :=
    callNested (r := r₂) code.build.1 code.build.2.1 read aligned (top₂.trans top₁) yes held.1
      held.2.1 held.2.2 nonnull
  dsimp only at link₃ top₃ g₃ y0 y1 y2 same₃
  obtain rfl := same₃.symm
  obtain ⟨_, ⟨_, r₄, _⟩, four, _, step', pc₄, top₄, g₄, version, start, count₄, more, nil₄, nil₄',
      rfl⟩ :=
    Program.extract (r := r₃) (bytes := redeem) (data := ptr + 1) code.split.1 code.split.2.1
      ((FinalData.textAway write code.split.2.1.2).storeField 8 8 (by decide))
      (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) top₃
      (by rw [link₃]; decide +kernel) y0 y1 (script.field 1 _ (by omega))
      ((outside.storeField 8 8 (by decide)).field 1 _ (by omega))
      (by
        intro i lt
        have at_ := contents (1 + i) (by omega)
        have same : redeem[i] = sig[1 + i] := by
          simp only [single, Nat.add_comm 1 i, List.getElem_cons_succ]
        rw [same, ← at_]
        refine congrArg _ ?_
        rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
        rfl) found
  dsimp only at pc₄ top₄ g₄ version start count₄ more nil₄ nil₄'
  rw [link₃] at pc₄
  subst pc₄
  have only : Framed m (storeLE 8 m (sp + 8) (ptr + 1)) sp 153 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have high : High sp m (storeLE 8 m (sp + 8) (ptr + 1)) := High.store (by decide)
  replace kept := kept.high high
  obtain ⟨last, t, five, ret, final, pc₅, rsp, g₅, x₅, y₅, mem⟩ :=
    storeProgram (r := r₄)
      (only.mapped (FinalData.textAway write code.build.2.1.2) code.build.1) code.build.2.1 safe
      read aligned top₄ object lined kept.2.1 kept.1 even
      (by simpa using apart.field 0 8 (by decide)) ⟨nil₄, nil₄'⟩ flag ((only _ _ alone).trans off)
      clear
  refine ⟨last, t, ((one.trans (two.tail step)).trans (three.trans (four.tail step'))).trans five,
    ret, final, pc₅, rsp, g₅.trans (g₄.trans (g₃.trans (g₂.trans g₁))), x₅, y₅, _, only,
    high.2 88 8 (by decide) (by decide), ?_⟩
  rw [mem, version, start, count₄, more, y2, BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.RV64.BuildWitness
