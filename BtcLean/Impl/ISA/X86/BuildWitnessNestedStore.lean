import BtcLean.Impl.ISA.X86.BuildWitnessNative
import BtcLean.Impl.ISA.X86.BuildWitnessNestedCall
import BtcLean.Impl.ISA.X86.ExecuteShortEqual

/-!
  # btcd's buildWitnessProgram stores a nested witness program on x86-64

  canonicalDataPushScript has returned the push of the redeem script.

  Checked claims:
  * The helper compares the push with the input script. Both are equal.
  * It stores the version and the program in the engine and returns a nil error.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.BuildWitness (stored)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {R : Word → Prop} {sp vm ptr cap ra bp w c : Word}
  {sig redeem program : List UInt8} {ver : Nat} {s : State}

/-- If the input script is the push that canonicalDataPushScript has returned, then the
helper stores the witness program of the redeem script in the engine and returns a
nil error. -/
theorem nested_store (pc : s.pc = btcdAMD64BuildWitnessProgramBase + 372)
    (top : s.regs 4 = frame sp + 8) (nil : s.regs 7 = 0) (count : s.regs 3 = word sig.length)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (kept : Kept s.mem sp vm ptr (word sig.length) cap bp ra w)
    (held : Redeem s.mem sp (ptr + 1) (word redeem.length) c)
    (single : sig = UInt8.ofNat redeem.length :: redeem) (wide : 8 ≤ sig.length ∨ Execute.Blocks p)
    (found : Script.witnessProgram? redeem = some (ver, program))
    (code : NestedCode p R sp s.mem) (read : UserSpan p.readable (frame sp) 161)
    (write : UserSpan p.writable (frame sp) 161) (canonical : ra.toNat < 2 ^ 47)
    (script : UserSpan p.readable ptr sig.length)
    (outside : DisjointRead (frame sp) 161 ptr sig.length)
    (contents : ∀ i (hi : i < sig.length), s.mem (ptr + word i) = sig[i].toBitVec)
    (fresh : UserSpan p.readable (s.regs 0) sig.length)
    (away : DisjointRead (frame sp) 8 (s.regs 0) sig.length) (differ : ptr ≠ s.regs 0)
    (copy : ∀ i (hi : i < sig.length), s.mem (s.regs 0 + word i) = sig[i].toBitVec)
    (object : UserSpan p.writable vm 440) (apart : DisjointRead vm 440 (frame sp) 161)
    (safe : DisjointRead vm 440 btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (flag : UserSpan p.readable btcdAMD64Barrier 4) (off : readLE s.mem btcdAMD64Barrier 4 = 0)
    (clear : DisjointRead vm 440 btcdAMD64Barrier 4)
    (alone : DisjointRead (frame sp) 161 btcdAMD64Barrier 4) :
    Returns p s (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = s.regs 14 ∧
      t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      ∃ mid, Framed s.mem mid (frame sp) 161 ∧
        t.mem = stored mid vm (word ver) (ptr + 3) (word program.length) (c + -2)) := by
  have few := Program.size found
  have total : sig.length = redeem.length + 1 := by rw [single]; simp
  have zero (a : Word) : a + 0 = a := BitVec.add_zero a
  have bottom {x : Memory} {v : Word} : High sp x (storeLE 8 x (frame sp) v) := by
    have := High.store (sp := sp) (m := x) (off := 0) (v := v) (by decide)
    rwa [zero] at this
  have within {m x : Memory} {v : Word} (h : Framed m x (frame sp) 161) :
      Framed m (storeLE 8 x (frame sp) v) (frame sp) 161 := by
    have := h.write (off := 0) (width := 8) (v := v) (by decide)
    rwa [zero] at this
  have slot : UserSpan p.readable (frame sp) 8 := by simpa using read.field 0 8 (by decide)
  have own := textAway write code.build.2.1
  obtain ⟨_, r, f, m, tls⟩ := s
  dsimp only at pc top nil count lo hi kept held code contents fresh away differ copy off ⊢
  subst pc
  -- the comparison
  obtain ⟨_, ⟨_, r₁, f₁, _, tls⟩, one, rfl, top₁, bp₁, g₁, rfl, l₁, h₁, x0, x3, x1, rfl⟩ :=
    callCompare (f := f) (fs := tls) code.build.1 code.build.2.1 read write top nil kept.start
      kept.size count
  dsimp only at top₁ bp₁ g₁ l₁ h₁ x0 x3 x1
  have frame₁ : Framed m (storeLE 8 m (frame sp) (btcdAMD64BuildWitnessProgramBase + 406))
      (frame sp) 161 := within fun _ _ _ => rfl
  have only : Framed m (storeLE 8 m (frame sp) (btcdAMD64BuildWitnessProgramBase + 406)) (frame sp)
      8 := by
    have := Framed.write (off := 0) (width := 8) (v := btcdAMD64BuildWitnessProgramBase + 406)
      (by decide) (fun _ _ _ => rfl : Framed m m (frame sp) 8)
    rwa [zero] at this
  have link₁ : readLE (storeLE 8 m (frame sp) (btcdAMD64BuildWitnessProgramBase + 406))
      (frame sp) 8 = btcdAMD64BuildWitnessProgramBase + 406 := Scan.read_eight ..
  have loads {a : Word} (span : UserSpan p.readable a sig.length) :
      Execute.Loads p a sig.length := by
    rcases wide with wide | blocks
    · exact Execute.Loads.of_wide wide span
    · exact blocks.loads span (by omega)
  obtain ⟨_, ⟨_, r₂, f₂, _, tls⟩, two, _, step, pc₂, top₂, bp₂, g₂, fs₂, l₂, h₂, rfl, same, -⟩ :=
    Execute.memEqual_any (r := r₁) (f := f₁) (fs := tls) (a := ptr) (b := r 0) (n := sig.length)
      (frame₁.mapped (textAway write code.equal.2.1) code.equal.1) code.equal.2.1
      (frame₁.mapped (textAway write code.compare.2.1) code.compare.1) code.compare.2.1 differ x0 x3
      x1 (by omega) (by omega) (loads script) (loads fresh) (by rw [top₁]; exact slot)
      (by rw [top₁, link₁]; decide)
  dsimp only at pc₂ top₂ bp₂ g₂ fs₂ l₂ h₂ same
  rw [top₁, link₁] at pc₂
  subst pc₂ fs₂
  have yes : (r₂ 0).truncate 8 = 1 := same.mpr fun j lt =>
    (frame₁.byte outside lt).trans ((contents j lt).trans ((copy j lt).symm.trans
      (only.byte away lt).symm))
  replace kept := kept.high (bottom (v := btcdAMD64BuildWitnessProgramBase + 406))
  replace held := held.high (bottom (v := btcdAMD64BuildWitnessProgramBase + 406))
  have nonnull : ptr + 1 ≠ 0 := by
    intro bad
    have low := (script.2 0 (by omega)).1
    rw [show ptr + BitVec.ofNat 64 0 = ptr from zero _] at low
    have := congrArg BitVec.toNat bad
    rw [BitVec.toNat_add] at this
    change (ptr.toNat + 1) % 2 ^ 64 = 0 at this
    omega
  -- the redeem script
  obtain ⟨_, ⟨_, r₃, f₃, _, tls⟩, three, rfl, top₃, bp₃, g₃, rfl, l₃, h₃, y0, y3, y1, rfl⟩ :=
    callNested (f := f₂) (fs := tls) (frame₁.mapped own code.build.1) code.build.2.1 read write
      (top₂.trans (by rw [top₁])) yes held.1 held.2.1 held.2.2 nonnull
  dsimp only at top₃ bp₃ g₃ l₃ h₃ y0 y3 y1
  have frame₃ := within (v := btcdAMD64BuildWitnessProgramBase + 605) frame₁
  replace kept := kept.high (bottom (v := btcdAMD64BuildWitnessProgramBase + 605))
  have gap := textAway write code.split.2.1
  have link₃ : readLE (storeLE 8 (storeLE 8 m (frame sp) (btcdAMD64BuildWitnessProgramBase + 406))
      (frame sp) (btcdAMD64BuildWitnessProgramBase + 605)) (frame sp) 8 =
      btcdAMD64BuildWitnessProgramBase + 605 := Scan.read_eight ..
  obtain ⟨_, ⟨_, r₄, f₄, _, tls⟩, four, _, step', pc₄, top₄, bp₄, g₄, fs₄, l₄, h₄, version, start,
      count₄, more, nil₄, nil₄', rfl⟩ :=
    Program.extract (r := r₃) (f := f₃) (fs := tls) (bytes := redeem) (data := ptr + 1)
      (frame₃.mapped gap code.split.1) code.split.2.1 (gap.storeField 8 8 (by decide))
      (write.field 8 8 (by decide)) top₃ slot (by rw [link₃]; decide) y0 y3
      (script.field 1 _ (by omega)) ((outside.storeField 8 8 (by decide)).field 1 _ (by omega))
      (by
        intro i lt
        have at_ :=
          (frame₃.byte outside (i := 1 + i) (by omega)).trans (contents (1 + i) (by omega))
        have same : redeem[i] = sig[1 + i] := by
          simp only [single, Nat.add_comm 1 i, List.getElem_cons_succ]
        rw [same, ← at_]
        refine congrArg _ ?_
        rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
        rfl) found
  dsimp only at pc₄ top₄ bp₄ g₄ fs₄ l₄ h₄ version start count₄ more nil₄ nil₄'
  rw [link₃] at pc₄
  subst pc₄ fs₄
  have frame₄ := frame₃.write (off := 8) (width := 8) (v := ptr + 1) (by decide)
  replace kept := kept.high (High.store (sp := sp) (off := 8) (v := ptr + 1) (by decide))
  obtain ⟨last, t, five, ret, final, pc₅, rsp, rbp, g₅, fs₅, l₅, h₅, x₅, y₅, mem⟩ :=
    storeProgram (f := f₄) (fs := tls) (frame₄.mapped own code.build.1) code.build.2.1 safe read
      top₄ object kept.recv kept.saved kept.dest canonical apart ⟨nil₄, nil₄'⟩ flag
      ((frame₄ _ _ alone).trans off) clear
  have restore : frame sp + 104 = sp + 8 :=
    (BitVec.add_assoc (frame sp) 96 8).symm.trans (congrArg (· + 8) (link sp))
  refine ⟨last, t, ((one.trans (two.tail step)).trans (three.trans (four.tail step'))).trans five,
    ret, final, pc₅, rsp.trans restore, rbp, g₅.trans (g₄.trans (g₃.trans (g₂.trans g₁))), fs₅,
    l₅.trans (l₄.trans (l₃.trans (l₂.trans (l₁.trans lo)))),
    h₅.trans (h₄.trans (h₃.trans (h₂.trans (h₁.trans hi)))), x₅, y₅, _, frame₄, ?_⟩
  rw [mem, version, start, count₄, more, y1, BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.X86.BuildWitness
