import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.CheckSigFrame
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.X86.EvalCheckerTag
import BtcLean.Impl.ISA.X86.EvalCheckerKeyTag
import BtcLean.Impl.ISA.X86.EvalCheckerKeyCopy
import BtcLean.Impl.ISA.X86.EvalCheckerSize
import BtcLean.Impl.ISA.X86.PieceTactic
import BtcLean.Impl.ISA.X86.Session
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.Calling

/-!
  # Entering the x86-64 ECDSA checker

  CheckECDSASignature saves the caller's registers and looks at the first
  byte of the key. The byte determines the only length that the checker
  accepts. Every other key gives the answer zero.

  Checked claims:
  * An empty key and a key of the wrong length reach the exit with zero.
  * Every other key reaches the copy with its length in RDX.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

/-- The entry of CheckECDSASignature. -/
abbrev checkRule : Word := coreAMD64CheckECDSASignatureBase

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs back guard vecSig vecKey ptr checker script version : Word} {key : List UInt8}

/-- The words that the checker's epilogue reads. -/
def checkSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(152, guard), (168, g 3), (176, g 12), (184, g 13), (192, g 14), (200, g 15), (208, g 5),
    (216, back)]

/-- The prologue and the comparison with the empty range. -/
theorem checkerPrologue (linked : Linked p m) (room : StackRoom p 61440 224 0 sp)
    (top : r 4 = sp + 216#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 216#64) 8 = back)
    (keyArg : r 2 = vecKey) (access : UserSpan p.readable vecKey 16)
    (gap : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 vecKey 16)
    (first : readLE m vecKey 8 = ptr) (last : readLE m (vecKey + 8#64) 8 = ptr + word key.length)
    (small : key.length < 2 ^ 31) :
    CheckedArrives p ⟨checkRule + 0, r, f, m, fs⟩ (fun t =>
      t.pc = checkRule + (if key = [] then 91 else 54) ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 208#64 ∧ t.regs 12 = r 6 ∧ t.regs 6 = ptr ∧
      t.regs 0 = ptr + word key.length ∧ t.regs 7 = r 7 ∧ t.regs 1 = r 1 ∧ t.regs 8 = r 8 ∧
      Changes (spots sp [(152, 8), (168, 48)]) m t.mem ∧
      Slots t.mem sp (checkSaved g guard back)) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  rw [calleeSaved_all] at kept
  have a8 : UserSpan p.readable (vecKey + 8#64) 8 := access.field 8 8 (by decide)
  have a0 : UserSpan p.readable vecKey 8 := by simpa using access.field 0 8 (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 vecKey 8 := fun i lt => gap i (by omega)
  x86_steps 8 linked ex room [top, keyArg, first, last, StackReads.foreign away,
    StackReads.foreignTop away, StackReads.foreign g8, StackReads.foreignTop g8,
    StackReads.foreign g0, StackReads.foreignTop g0, canary] 91 54
  refine ⟨?_, _, .refl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by spot_changes, ?_⟩
  · dsimp only
    split <;> decide
  · by_cases empty : key = []
    · subst empty
      simp [word]
    · have some : 0 < key.length := List.length_pos_iff.mpr empty
      rw [BEq.comm (a := ptr), Counts.differ ptr some (by omega)]
      simp [empty]
  · simp only [Slots, checkSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [kept, link]

private def low (tag : UInt8) (offset : Word) : Word :=
  ((tag.toBitVec.zeroExtend 64 + offset).truncate 32).zeroExtend 64 <<< 56

private def pair (tag : UInt8) (offset : Word) : Bool :=
  let one := ((1 : BitVec 8).zeroExtend 64) <<< 56
  decide ((low tag offset).toNat < one.toNat) || low tag offset == one

private def four (tag : UInt8) : Bool :=
  (tag.toBitVec.zeroExtend 64 <<< 56) == ((4 : BitVec 8).zeroExtend 64 <<< 56)

/-- The two range tests and the comparison classify every byte. -/
private theorem tagTests (tag : UInt8) : Eval.Checker.keyRoute tag =
    if pair tag (-2) then 560 else if pair tag (-6) then 104 else if four tag then 104 else 91 := by
  have all : ∀ i : Fin 256, Eval.Checker.keyRoute ⟨⟨i⟩⟩ = if pair ⟨⟨i⟩⟩ (-2) then 560 else
      if pair ⟨⟨i⟩⟩ (-6) then 104 else if four ⟨⟨i⟩⟩ then 104 else 91 := by decide +kernel
  exact all tag.toBitVec.toFin

/-- The first byte of the key selects the expected length. -/
theorem checkerTag (linked : Linked p m) {tag : UInt8} (val : m (r 6) = tag.toBitVec)
    (read : UserSpan p.readable (r 6) 1) :
    CheckedArrives p ⟨checkRule + 54, r, f, m, fs⟩ (fun t =>
      t.pc = checkRule + word (Eval.Checker.keyRoute tag) ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 0 = r 0 ∧ t.regs 6 = r 6 ∧ t.regs 5 = r 5 ∧ t.regs 4 = r 4 ∧
      t.regs 12 = r 12 ∧ t.regs 3 = r 7 ∧ t.regs 14 = r 1 ∧
      t.regs 13 = ((r 8).truncate 32).zeroExtend 64) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  rw [tagTests]
  x86_block linked
  simp only [addZero, zeroAdd, readByte, val]
  refine ⟨read, ?_⟩
  split
  · rename_i comp
    have small : pair tag (-2) = true := comp
    rw [ite_eq_left small]
    exact ⟨(ex.2 560 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rename_i comp
  have large : ¬ pair tag (-2) = true := comp
  rw [ite_eq_right large]
  x86_block linked
  simp only [zeroAdd]
  split
  · rename_i hybrid
    have yes : pair tag (-6) = true := hybrid
    rw [ite_eq_left yes]
    exact ⟨(ex.2 104 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rename_i hybrid
  have no : ¬ pair tag (-6) = true := hybrid
  rw [ite_eq_right no]
  x86_block linked
  split
  · rename_i plain
    have yes : four tag = true := plain
    rw [ite_eq_left yes]
    exact ⟨(ex.2 104 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rename_i plain
  have no : ¬ four tag = true := plain
  rw [ite_eq_right no]
  exact ⟨(ex.2 91 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A key that is refused gives the answer zero. -/
theorem checkerZero (linked : Linked p m) :
    CheckedArrives p ⟨checkRule + 91, r, f, m, fs⟩ (fun t => t.pc = checkRule + 461 ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 0 = 0) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  x86_block linked 461
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Disjoint ranges that do not wrap lie one after the other. -/
private theorem ordered {a b : Word} {n : Nat} (away : DisjointRead a n b n) :
    b.toNat + n ≤ a.toNat ∨ a.toNat + n ≤ b.toNat := by
  by_contra! close
  rcases Nat.lt_or_ge b.toNat a.toNat with lt | ge
  · have := away (a.toNat - b.toNat) (by omega)
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  · have := away 0 (by omega)
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega

/-- The word copy and the last byte. -/
private theorem copyKey {src dst : Word} {count : Nat} (linked : Linked p m) (fromKey : r 6 = src)
    (toKey : r 7 = dst) (words : (r 1).toNat = count) (zero : r 0 = 0)
    (df : (r dfSlot).getLsbD 0 = false) (read : UserSpan p.readable src (8 * count + 1))
    (write : UserSpan p.writable dst (8 * count + 1))
    (away : DisjointRead dst (8 * count + 1) src (8 * count + 1)) :
    CheckedArrives p ⟨checkRule + 139, r, .logic false 1, m, fs⟩ (fun t =>
      t.pc = checkRule + 151 ∧ t.fsBase = fs ∧ SeparateWords src dst count ∧
      t.mem = Eval.Checker.keyBytes m src dst count ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 3 = r 3 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have ex := (linked .checker).2
  have code := (linked .checker).1
  simp only [Code.base, Code.image] at code ex
  have rwords : UserSpan p.readable src (8 * count) := by
    simpa using read.field 0 (8 * count) (by omega)
  have wwords : UserSpan p.writable dst (8 * count) := by
    simpa using write.field 0 (8 * count) (by omega)
  have big := read.1
  have big2 := write.1
  have order := ordered away
  have sep : SeparateWords src dst count := ⟨rwords.1, wwords.1, by omega⟩
  have last : DisjointRead dst (8 * count) (src + word (8 * count)) 1 := fun i lt =>
    le_trans (by omega) ((away.field (8 * count) 1 (by omega)) i lt)
  x86_block code
  have clear : (⟨checkRule + 139#64, r, .logic false 1, m, fs⟩ : State).directionFlag = false := df
  simp only [fromKey, toKey, words, ite_eq_left (And.intro clear sep)]
  refine ⟨⟨rwords, wwords⟩, ?_⟩
  have copied := (Eval.Checker.wordsFrame m src dst count).mapped
    (Eval.Payload.textAway wwords ex) code
  x86_block copied
  x86_block copied
  simp only [zero, zeroAdd, addZero]
  rw [Eval.Checker.wordsFrame m src dst count _ _ last]
  exact ⟨read.field (8 * count) 1 (le_refl _), write.field (8 * count) 1 (le_refl _),
    (ex.2 151 (by decide +kernel)).1, _, .refl,
    rfl, rfl, sep, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A key of the right shape is copied to the frame. Any other key gives
the answer zero. -/
theorem checkerKey (linked : Linked p m) (room : StackRoom p 61440 224 0 sp) (top : r 4 = sp)
    (bp : r 5 = sp + 208#64) (df : (r dfSlot).getLsbD 0 = false) (some : key ≠ [])
    (first : r 6 = ptr) (last : r 0 = ptr + word key.length) (small : key.length < 2 ^ 30)
    (read : UserSpan p.readable ptr key.length)
    (away : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 ptr key.length)
    (data : ShaReply.argument m ptr (word key.length) = key) :
    CheckedArrives p ⟨checkRule + 54, r, f, m, fs⟩ (fun t => t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 208#64 ∧
      ((¬Spend.HasKeyShape key ∧ t.pc = checkRule + 461 ∧ t.regs 0 = 0 ∧ t.mem = m) ∨
        (Spend.HasKeyShape key ∧ t.pc = checkRule + 167 ∧
          t.regs 12 = r 12 ∧ t.regs 3 = r 7 ∧ t.regs 14 = r 1 ∧ t.regs 15 = sp + 80#64 ∧
          t.regs 13 = ((r 8).truncate 32).zeroExtend 64 ∧
          Changes (spots sp [(80, 65)]) m t.mem ∧
          ShaReply.argument t.mem (sp + 80#64) (word key.length) = key))) := by
  obtain ⟨tag, rest, rfl⟩ := List.exists_cons_of_ne_nil some
  have code := (linked .checker).1
  have ex := (linked .checker).2
  simp only [Code.base, Code.image] at code ex
  have val : m (r 6) = tag.toBitVec := by
    have := slice_byte data (i := 0) (by simp)
    rw [first]
    simpa [word] using this
  obtain ⟨-, a, path1, pc1, tls1, mem1, a0, a6, a5, a4, a12, a3, a14, a13⟩ := checkerTag (f := f)
    (fs := fs) linked val (first ▸ span_part (S := (ptr, _)) read (Part.head (by simp)) (by simp))
  have refuse {t : State} (path : CheckedTrace p ⟨checkRule + 54, r, f, m, fs⟩ t)
      (pc : t.pc = checkRule + 91) (tls : t.fsBase = fs) (mem : t.mem = m) (stack : t.regs 4 = sp)
      (frame : t.regs 5 = sp + 208#64)
      (bad : ¬Spend.HasKeyShape (tag :: rest)) :
      CheckedArrives p ⟨checkRule + 54, r, f, m, fs⟩ (fun t => t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = sp + 208#64 ∧
        ((¬Spend.HasKeyShape (tag :: rest) ∧ t.pc = checkRule + 461 ∧ t.regs 0 = 0 ∧ t.mem = m) ∨
        (Spend.HasKeyShape (tag :: rest) ∧ t.pc = checkRule + 167 ∧
          t.regs 12 = r 12 ∧ t.regs 3 = r 7 ∧ t.regs 14 = r 1 ∧ t.regs 15 = sp + 80#64 ∧
          t.regs 13 = ((r 8).truncate 32).zeroExtend 64 ∧
          Changes (spots sp [(80, 65)]) m t.mem ∧ ShaReply.argument t.mem (sp + 80#64)
            (word (tag :: rest).length) = tag :: rest))) := by
    obtain ⟨pc0, r0, f0, m0, fs0⟩ := t
    dsimp only at *
    subst pc tls mem
    obtain ⟨-, v, path2, pc, tls, mem, stack2, five, zero⟩ := checkerZero (r := r0) (f := f0)
      (fs := fs0) linked
    exact ⟨by dsimp only; decide, v, path.trans path2, tls, stack2.trans stack,
      five.trans frame, .inl ⟨bad, pc, zero, mem⟩⟩
  by_cases known : Spend.keySize tag = 0
  · refine refuse path1 ?_ tls1 mem1 (a4.trans top) (a5.trans bp)
      (by simp [Spend.HasKeyShape, known])
    rw [pc1]
    simp [Eval.Checker.keyRoute, known, word]
  obtain ⟨pc0, r1, f1, m1, fs1⟩ := a
  dsimp only at *
  subst pc1 tls1 mem1
  obtain ⟨-, b, path2, pc2, tls2, mem2, b1, b2, bk⟩ := Eval.Checker.expectedSize (f := f1)
    (fs := fs1) (r := r1) code ex tag known
  obtain ⟨pc0, r2, f2, m2, fs2⟩ := b
  dsimp only at *
  subst pc2 tls2 mem2
  obtain ⟨-, c, path3, pc3, tls3, mem3, c0, ck⟩ := Eval.Checker.measure (f := f2) (fs := fs2)
    (r := r2) code ex
  have diff : r2 0 - r2 6 = word (tag :: rest).length := by
    rw [bk 0 (by simp), bk 6 (by simp), a0, a6, first, last, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [diff, b1] at pc3
  have path := (path1.trans path2).trans path3
  have stack3 : c.regs 4 = sp := (ck 4 (by decide)).trans ((bk 4 (by simp)).trans (a4.trans top))
  have fits : Spend.keySize tag < 2 ^ 30 := by
    unfold Spend.keySize
    split_ifs <;> decide
  by_cases shape : Spend.HasKeyShape (tag :: rest)
  · have size : (tag :: rest).length = Spend.keySize tag := shape
    rw [ite_eq_left (by rw [size])] at pc3
    obtain ⟨tags, count, len, valid⟩ := Eval.Checker.keyLayout shape
    have few : 8 * count + 1 ≤ 65 := by omega
    obtain ⟨pc0, r3, f3, m3, fs3⟩ := c
    dsimp only at *
    subst pc3 tls3 mem3
    have keep3 (j : Nat) (mem : j ∈ [3, 5, 12, 13, 14]) : r3 j = r1 j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rw [ck j (by omega), bk j (by simp; omega)]
    obtain ⟨-, d, path4, pc4, tls4, mem4, d1, d0, df4, d6, d7, d15, d4, d5, d3, d12, d13, d14⟩ :=
      Eval.Checker.keyCount (f := f3) (fs := fs3) (r := r3) (sp := sp) (count := count) code ex
        ((keep3 5 (by simp)).trans (a5.trans bp))
        (by rw [ck 2 (by decide), b2, b1, ← size, len]) valid
    have path4 : CheckedTrace p ⟨checkRule + 54, r, f, m3, fs3⟩ d := path.trans path4
    have df5 : (d.regs dfSlot).getLsbD 0 = false := path4.direction.trans df
    obtain ⟨pc0, r4, f4, m4, fs4⟩ := d
    dsimp only at *
    subst pc4 tls4 mem4 df4
    have src : r4 6 = ptr :=
      d6.trans ((ck 6 (by decide)).trans ((bk 6 (by simp)).trans (a6.trans first)))
    have room2 : UserSpan p.writable (sp + 80#64) (8 * count + 1) :=
      span_part (S := (sp + 80#64, 65)) (room.store 80 65 (by decide)) (Part.head few)
        (by dsimp only; omega)
    have gap : DisjointRead (sp + 80#64) (8 * count + 1) ptr (8 * count + 1) := by
      rw [len] at away
      have part : Part (sp + 80#64, 8 * count + 1) (sp - BitVec.ofNat 64 61440, 61664) := by
        rw [show sp - BitVec.ofNat 64 61440 = sp + (0 - 61440#64) by simp [BitVec.sub_eq_add_neg]]
        refine Part.offsets (k := 61664) ?_
        rw [show (80#64 - (0 - 61440#64)).toNat = 61520 by decide]
        omega
      exact (Apart.mono (Apart.of_reads (r := (ptr, 8 * count + 1)) away) part).reads
    obtain ⟨-, e, path5, pc5, tls5, sep, mem5, e4, e5, e3, e12, e13, e14, e15⟩ := copyKey
      (fs := fs4) linked src d7 d1 d0 df5 (len ▸ read) room2 gap
    have path5 : CheckedTrace p ⟨checkRule + 54, r, f, m4, fs4⟩ e := path4.trans path5
    have bytes : ShaReply.argument e.mem (sp + 80#64) (word (8 * count + 1)) = tag :: rest := by
      rw [len] at data
      refine Eq.trans (slice_congr (by omega) fun i lt => ?_) data
      rw [mem5]
      exact Eval.Checker.keyBytes_read m4 sep (by have := room2.1; omega) lt
    have keep : Changes (spots sp [(80, 65)]) m4 e.mem := by
      have one : Changes [(sp + 80#64, 8 * count + 1)] m4 e.mem := by
        rw [mem5]
        exact .framed (Eval.Checker.keyBytes_frame m4 ptr (sp + 80#64) count) List.mem_cons_self
      exact one.parts (by simpa [spots] using Part.head few)
    have linked5 := linked.trace path5
    have code5 := (linked5 .checker).1
    simp only [Code.base, Code.image] at code5
    have val5 : e.mem (sp + 80#64) = tag.toBitVec := by
      have := slice_byte bytes (i := 0) (by simp)
      simpa [word] using this
    obtain ⟨pc0, r5, f5, m5, fs5⟩ := e
    dsimp only at *
    subst pc5 tls5
    obtain ⟨-, w, path6, pc6, tls6, mem6, w4, w5, w3, w12, w13, w14, w15⟩ :=
      Eval.Checker.copiedTag (f := f5) (fs := fs5) code5 ex (e5.trans d5) tag val5
        (room.load 80 1 (by decide)) tags
    refine ⟨by dsimp only; decide, w, path5.trans path6, tls6, ?_, w5, .inr ⟨shape, pc6, ?_, ?_,
      ?_, w15.trans (e15.trans d15), ?_, mem6 ▸ keep, ?_⟩⟩
    · exact w4.trans (e4.trans (d4.trans stack3))
    · exact w12.trans (e12.trans (d12.trans ((keep3 12 (by simp)).trans a12)))
    · exact w3.trans (e3.trans (d3.trans ((keep3 3 (by simp)).trans a3)))
    · exact w14.trans (e14.trans (d14.trans ((keep3 14 (by simp)).trans a14)))
    · exact w13.trans (e13.trans (d13.trans ((keep3 13 (by simp)).trans a13)))
    · rw [mem6, len]
      exact bytes
  · have size : ¬(tag :: rest).length = Spend.keySize tag := shape
    rw [ite_eq_right (fun eq => size ?_)] at pc3
    · exact refuse path pc3 tls3 mem3 stack3
        ((ck 5 (by decide)).trans ((bk 5 (by simp)).trans (a5.trans bp))) shape
    · have := congrArg BitVec.toNat eq
      simp only [word, BitVec.toNat_ofNat] at this
      omega

end BtcLean.Impl.ISA.X86.CheckSig
