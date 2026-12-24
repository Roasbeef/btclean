import BtcLean.Impl.ISA.SegwitModes
import BtcLean.Impl.ISA.X86.SegwitCalls
import BtcLean.Impl.ISA.X86.SegwitPrologue

/-!
  # The branches of the btcd BIP143 serializer on x86-64

  The hash type decides which cached hashes the serializer writes. The shape
  of the script code decides between the raw script and the expanded P2WPKH
  form.

  Checked claims:
  * Each branch goes to the block for its case, and memory stays the same.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g tab d : Word} {depth : Nat} {I : Word → Prop}
  {start first : Memory} {l : Fields} {cost : Nat} {msg : List UInt8} {s : State}
  {o tx row x script size f' b : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem seven (x : Word) : x.getLsbD 7 = true ↔ x &&& 128 ≠ 0 := by
  constructor <;> intro h <;> bv_decide

/-- A comparison of one byte compares the loaded values. -/
private theorem byte (m : Memory) (a k : Word) (small : k < 256#64) :
    readLE m a 1 <<< 56 = k <<< 56 ↔ readLE m a 1 = k := by
  simp only [readLE]
  constructor <;> intro h <;> bv_decide

/-- The bit for ANYONECANPAY selects the zero hash. -/
theorem routePrevouts (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 199) sp g s) (typeAt : readLE s.mem (sp + 52) 4 = x) :
    CheckedArrives p s (fun u =>
      Runs (if x &&& 128 = 0 then here + 209 else here + 258) sp g u ∧
        u.regs 0 = s.regs 0 ∧ u.mem = s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, load32]
  rw [typeAt]
  refine ⟨h.get user (by decide), ?_⟩
  by_cases none : x &&& 128 = 0
  · rw [ite_eq_left none, ite_eq_right fun set => (seven x).mp set none]
    exact ⟨by dsimp only; decide, _, .refl,
      at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  rw [ite_eq_right none, ite_eq_left ((seven x).mpr none)]
  exact ⟨by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The choice after both ways of writing the first hash. -/
private theorem pickSequences {m : Memory} {r : Nat → Word} {fs : Word}
    (text : BtcLean.Impl.Btcd.RiscV.Text.Mapped here btcdAMD64WitnessSignatureHashFunc m)
    (ex : UserSpan p.executable here btcdAMD64WitnessSignatureHashFunc.size)
    (at_ : r 4 = sp ∧ r 14 = g ∧ r 46 = 0 ∧ r 47 = 0) (loaded : r 2 = x) :
    CheckedArrives p ⟨here + 299, r, .bit (x.getLsbD 7), m, fs⟩ (fun u =>
      Runs (if x &&& 128 = 0 ∧ x &&& 31 ||| 1 ≠ 3 then here + 312 else here + 356) sp g u ∧
        u.mem = m) := by
  x86_block text
  have done {q : Nat → Word} {f : Flags} {a b : Word}
      (keep : q 4 = r 4 ∧ q 14 = r 14 ∧ q 46 = r 46 ∧ q 47 = r 47) (same : a = b)
      (low : a.toNat < 2 ^ 47) :
      CheckedArrives p ⟨a, q, f, m, fs⟩ (fun u => Runs b sp g u ∧ u.mem = m) :=
    ⟨low, _, .refl, ⟨same, keep.1.trans at_.1, keep.2.1.trans at_.2.1,
      keep.2.2.1.trans at_.2.2.1, keep.2.2.2.trans at_.2.2.2⟩, rfl⟩
  by_cases none : x &&& 128 = 0
  swap
  · rw [ite_eq_left ((seven x).mpr none), ite_eq_right fun both => none both.1]
    exact done ⟨rfl, rfl, rfl, rfl⟩ (by decide) (by decide)
  rw [ite_eq_right fun set => (seven x).mp set none]
  x86_block text
  simp only [loaded, low5, low5_bit]
  rw [show ((3 : Word).truncate 32).zeroExtend 64 = 3 from rfl]
  by_cases three : x &&& 31 ||| 1 = 3
  · rw [ite_eq_left (beq_iff_eq.mpr three), ite_eq_right fun both => both.2 three]
    exact done ⟨rfl, rfl, rfl, rfl⟩ (by decide) (by decide)
  rw [ite_eq_right fun eq => three (beq_iff_eq.mp eq), ite_eq_left ⟨none, three⟩]
  exact done ⟨rfl, rfl, rfl, rfl⟩ (by decide) (by decide)

/-- The sequences are hashed only for the hash type ALL without ANYONECANPAY. -/
theorem routeSequences (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (from_ : b = here + 246 ∨ b = here + 291) (at_ : Runs b sp g s)
    (typeAt : readLE s.mem (sp + 52) 4 = x) :
    CheckedArrives p s (fun u =>
      Runs (if x &&& 128 = 0 ∧ x &&& 31 ||| 1 ≠ 3 then here + 312 else here + 356) sp g u ∧
        u.mem = s.mem) := by
  rcases from_ with rfl | rfl
  · refine block h code at_ fun f fs text ex => ?_
    x86_block text
    simp only [zeroAdd, at_.stack, load32]
    rw [typeAt]
    exact ⟨h.get user (by decide), pickSequences text ex
      ⟨at_.stack, at_.thread, at_.low, at_.high⟩ rfl⟩
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 299
  simp only [zeroAdd, at_.stack, load32]
  rw [typeAt]
  exact ⟨h.get user (by decide), pickSequences text ex
    ⟨at_.stack, at_.thread, at_.low, at_.high⟩ rfl⟩

/-- Skip the other case. -/
theorem joinSequences (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc))
    (at_ : Runs (here + 354) sp g s) :
    CheckedArrives p s (fun u => Runs (here + 394) sp g u ∧ u.mem = s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 394
  exact ⟨by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Skip the other case. -/
theorem joinScript (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc))
    (at_ : Runs (here + 978) sp g s) :
    CheckedArrives p s (fun u => Runs (here + 1008) sp g u ∧ u.mem = s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 1008
  exact ⟨by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Skip the other cases. -/
theorem joinOutputs (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc))
    (at_ : Runs (here + 1305) sp g s) :
    CheckedArrives p s (fun u => Runs (here + 1389) sp g u ∧ u.mem = s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 1389
  exact ⟨by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Skip the other case. -/
theorem joinNoOutputs (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc))
    (at_ : Runs (here + 1346) sp g s) :
    CheckedArrives p s (fun u => Runs (here + 1389) sp g u ∧ u.mem = s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 1389
  exact ⟨by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Find the record of the signed input and save its address. -/
theorem loadRow (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 394) sp g s) (txAt : readLE s.mem (sp + 104) 8 = tx)
    (indexAt : readLE s.mem (sp + 80) 8 = x) (read : UserSpan p.readable (tx + 8) 8)
    (count : UserSpan p.readable (tx + 16) 8)
    (entry : UserSpan p.readable (readLE s.mem (tx + 8) 8 + x <<< 3) 8)
    (inside : x.toNat < (readLE s.mem (tx + 16) 8).toNat)
    (rowAt : readLE s.mem (readLE s.mem (tx + 8) 8 + x <<< 3) 8 = row) :
    CheckedArrives p s (fun u => Runs (here + 438) sp g u ∧ u.regs 3 = row ∧
      u.mem = storeLE 8 s.mem (sp + 96) row) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, txAt, indexAt]
  refine ⟨h.get user (by decide), count, h.get user (by decide), ?_⟩
  have above : ¬(decide ((readLE s.mem (tx + 16) 8).toNat < x.toNat) ||
      readLE s.mem (tx + 16) 8 == x) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or]
    exact ⟨by omega, fun eq => by rw [eq] at inside; omega⟩
  rw [ite_eq_right above]
  x86_block text
  simp only [zeroAdd, addZero, at_.stack, rowAt]
  exact ⟨read, entry, h.grant user (by decide), by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The script code goes to WriteVarBytes unless it has the P2WPKH form. -/
theorem routeScript (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 529) sp g s) (sizeAt : readLE s.mem (sp + 64) 8 = size)
    (scriptAt : readLE s.mem (sp + 112) 8 = script)
    (first : size = 22 → UserSpan p.readable script 1)
    (second : size = 22 → UserSpan p.readable (script + 1) 1) (wrap : size = 22 → script + 2 ≠ 0)
    [Decidable (KeyHash s.mem script size)] :
    CheckedArrives p s (fun u =>
      Runs (if KeyHash s.mem script size then here + 585 else here + 980) sp g u ∧ u.mem = s.mem ∧
        (¬KeyHash s.mem script size → u.regs 7 = script ∧ u.regs 6 = size)) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, sizeAt]
  refine ⟨h.get user (by decide), ?_⟩
  have plain {q : Nat → Word} {f : Flags} (keep : Keeps q s.regs) (rdi : q 7 = script)
      (rsi : q 6 = size) (other : ¬KeyHash s.mem script size) :
      CheckedArrives p ⟨here + 567, q, f, s.mem, fs⟩ (fun u =>
        Runs (if KeyHash s.mem script size then here + 585 else here + 980) sp g u ∧
          u.mem = s.mem ∧ (¬KeyHash s.mem script size → u.regs 7 = script ∧ u.regs 6 = size)) := by
    x86_block text
    rw [ite_eq_right other]
    exact ⟨by dsimp only; decide, _, .refl, at_.next (by dsimp only; decide) keep, rfl,
      fun _ => ⟨rdi, rsi⟩⟩
  by_cases len : size = 22
  swap
  · rw [ite_eq_left (by simpa using len)]
    x86_block text 567
    simp only [zeroAdd, at_.stack, scriptAt]
    exact ⟨h.get user (by decide), plain ⟨rfl, rfl, rfl, rfl⟩ rfl rfl fun form => len form.1⟩
  rw [ite_eq_right (by simpa using len)]
  x86_block text
  simp only [zeroAdd, addZero, at_.stack, scriptAt]
  refine ⟨h.get user (by decide), first len, ?_⟩
  by_cases zero : readLE s.mem script 1 = 0
  swap
  · rw [ite_eq_left (by simpa using fun eq => zero ((byte _ _ 0 (by decide)).mp eq))]
    exact plain ⟨rfl, rfl, rfl, rfl⟩ rfl rfl fun form => zero form.2.1
  rw [ite_eq_right (by rw [zero]; decide)]
  x86_block text
  simp only [zeroAdd]
  refine ⟨second len, ?_⟩
  by_cases push : readLE s.mem (script + 1) 1 = 20
  swap
  · rw [ite_eq_left (by simpa using fun eq => push ((byte _ _ 20 (by decide)).mp eq))]
    exact plain ⟨rfl, rfl, rfl, rfl⟩ rfl rfl fun form => push form.2.2
  rw [ite_eq_right (by rw [push]; decide)]
  x86_block text
  simp only [zeroAdd]
  x86_block text
  rw [ite_eq_right (by simpa using wrap len), ite_eq_left ⟨len, zero, push⟩]
  exact ⟨by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, fun no =>
    absurd ⟨len, zero, push⟩ no⟩

/-- The output mode decides between the cached hash, the hash of one output and
the zero hash. -/
theorem routeOutputs (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 1123) sp g s) (modeAt : readLE s.mem (sp + 56) 4 = x)
    (flagAt : readLE s.mem (sp + 60) 4 = f') (txAt : readLE s.mem (sp + 104) 8 = tx)
    (indexAt : readLE s.mem (sp + 80) 8 = o) (count : UserSpan p.readable (tx + 40) 8) :
    CheckedArrives p s (fun u =>
      Runs (if x ≠ 3 then here + 1348
        else if f' = 3 ∧ o.toInt < (readLE s.mem (tx + 40) 8).toInt then here + 1169
        else here + 1307) sp g u ∧ u.mem = s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, load32]
  rw [modeAt]
  refine ⟨h.get user (by decide), ?_⟩
  by_cases three : x = 3
  swap
  · rw [ite_eq_left (by simpa using three), ite_eq_left three]
    exact ⟨by dsimp only; decide, _, .refl,
      at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [ite_eq_right (by simp [three]), ite_eq_right (not_not.mpr three)]
  x86_block text
  simp only [zeroAdd, at_.stack, load32]
  rw [flagAt]
  refine ⟨h.get user (by decide), ?_⟩
  by_cases single : f' = 3
  swap
  · rw [ite_eq_left (by simpa using single), ite_eq_right fun both => single both.1]
    exact ⟨by dsimp only; decide, _, .refl,
      at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [ite_eq_right (by simp [single])]
  x86_block text
  simp only [zeroAdd, at_.stack, indexAt, txAt]
  refine ⟨h.get user (by decide), h.get user (by decide), count, ?_⟩
  by_cases inside : o.toInt < (readLE s.mem (tx + 40) 8).toInt
  · rw [ite_eq_right (by simpa using inside), ite_eq_left ⟨single, inside⟩]
    exact ⟨by dsimp only; decide, _, .refl,
      at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [ite_eq_left (by simpa using inside), ite_eq_right fun both => inside both.2]
  exact ⟨by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Segwit
