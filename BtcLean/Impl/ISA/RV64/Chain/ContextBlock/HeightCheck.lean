import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Compare
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Refusal
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
  # The check of the first script in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `checkHeight`: the function accepts exactly the scripts that start with the expected one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell v t i d : Word} {script input : List UInt8} {c : Nat}
  {post : State → Prop}

/-- A size above 28 stays above it after the extension of its sign. -/
private theorem size_large {n : Nat} (large : 28 < n) (small : n < 2 ^ 32) :
    28 < (((BitVec.ofNat 64 n).setWidth 32).signExtend 64).toNat := by
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth_of_le (by decide), narrow_ofNat,
    toNat_small32 small]
  omega

/-- The sign does not matter for a sum of 32 bits. -/
private theorem sign_less (x y : Word) :
    ((((x.setWidth 32).signExtend 64) + y).setWidth 32).signExtend 64 =
      ((x + y).setWidth 32).signExtend 64 := by
  rw [BitVec.setWidth_add _ _ (by decide), narrow_signed, ← BitVec.setWidth_add _ _ (by decide)]

/-- The registers of the frame and the expected script. -/
private abbrev base : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 24]

set_option maxRecDepth 65536 in
/-- The function loads the size of the first script. The word is larger by 29 for a script in a
block. -/
private theorem measure (code : Linked p CoreBlockRV64.image heap) (u18 : u 18 = r 10)
    (found : FirstInput p (r 10) v t i input heap) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 496#64, u, heap⟩ fun t =>
      t.pc = coreRV64ContextualCheckBlockBase + 518#64 ∧ t.mem = heap ∧ Keeps base t.regs u ∧
      t.regs 15 = BitVec.ofNat 64 input.length ∧ t.regs 14 = i ∧ t.regs 12 = 28#64 ∧
      ∃ d, BytesAt p d input heap ∧ ((t.regs 13).toNat ≤ 28 ∧ i + 40#64 = d ∨
        28 < (t.regs 13).toNat ∧ readLE heap (i + 40#64) 8 = d) := by
  have code' := code .contextualCheckBlock
  obtain ⟨⟨shown1, fixed1⟩, first, ⟨shown2, fixed2⟩, tx, ⟨shown3, fixed3⟩, start, object⟩ := found
  have ⟨⟨shown4, fixed4⟩, small, d, stored, bytes⟩ := object
  rcases stored with ⟨total, short, place⟩ | ⟨total, ptr⟩
  · rv_run code' 518
    rw [word, sext_word (by omega), toNat_small (by omega), ite_eq_left short]
    refine .done ⟨rfl, rfl, by dsimp only; rv_keeps, by dsimp only; rv_fact, by dsimp only; rv_fact,
      by dsimp only; rv_fact, d, bytes, .inl ⟨?_, place⟩⟩
    dsimp only [Btcd.RiscV.put]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rwa [toNat_small (by omega)]
  · have large := size_large (n := input.length + 29) (by omega) (by omega)
    rv_run code' 518
    rw [word, ite_eq_right (by omega)]
    rv_run code' 518
    refine .done ⟨rfl, rfl, by dsimp only; rv_keeps, ?_, by dsimp only; rv_fact,
      by dsimp only; rv_fact, d, bytes, .inr ⟨?_, ptr⟩⟩
    · dsimp only [Btcd.RiscV.put]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [sign_less, size_word small]
    · dsimp only [Btcd.RiscV.put]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      exact large

set_option maxRecDepth 65536 in
/-- The byte loop and the test after it. -/
private theorem scan (stage : Stage p lib H cell (r 2 - 664#64) c r m u heap)
    (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (bytes : BytesAt p d input heap)
    (text : TempScript p H (r 2 - 664#64) script (r 2 - 664#64) heap)
    (u24 : u 24 = r 2 - 504#64) (some : 0 < script.length) (few : script.length ≤ 28)
    (enough : script.length ≤ input.length) (u22 : u 22 = BitVec.ofNat 64 script.length)
    (u15 : u 15 = r 2 - 664#64) (u14 : u 14 = d)
    (u11 : u 11 = r 2 - 664#64 + BitVec.ofNat 64 script.length)
    (bad : ¬script <+: input → ∀ u o, Refusal .height o →
      Stage p lib H cell (r 2 - 664#64) c r m u heap → u 22 ≤ 28#64 → u 24 = r 2 - 504#64 →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + o, u, heap⟩ post)
    (good : script <+: input → ∀ u, Stage p lib H cell (r 2 - 664#64) c r m u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1224#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 560#64, u, heap⟩ post := by
  have code := stage.saved.code
  have code' := code .contextualCheckBlock
  have own : Shown p.readable 1 (r 2 - 664#64, script.length) := by
    have whole : Owned p.readable p.writable 8 (r 2 - 664#64, 32) := by region
    have := shown_slice whole.toShown (o := 0) (k := script.length) (by omega)
    rwa [BitVec.add_zero] at this
  rcases script with _ | ⟨x, xs⟩
  · exact absurd some (by simp)
  rcases input with _ | ⟨y, ys⟩
  · exact absurd enough (by simp)
  rw [List.length_cons, List.length_cons] at enough
  rw [List.length_cons] at few
  refine (compareBytes code own bytes.given.shown text.same bytes.same (by omega) (by omega) u15 u14
    u11).bind ?_
  rintro ⟨_, q, fin⟩ ⟨same, keeps, ⟨pc, no⟩ | ⟨pc, yes⟩⟩
  · dsimp only at same pc keeps
    subst same pc
    refine bad no _ _ .differs { stage with regs := stage.regs.keep keeps (by decide) } ?_
      ((keeps 24 (by simp)).trans u24)
    rw [keeps 22 (by simp), u22, List.length_cons]
    exact BitVec.le_def.mpr (by rw [toNat_small (by omega)]; exact few)
  · dsimp only at same pc keeps
    subst same pc
    have q22 := (keeps 22 (by simp)).trans u22
    rv_run code' 1224
    rw [List.length_cons, toNat_small (by omega)]
    refine leads_branch (fun more => absurd more (by omega)) fun _ => ?_
    refine good yes _ { stage with
      regs := (stage.regs.keep keeps (by decide)).keep (l := [2, 8, 9, 18, 19, 20, 21, 3, 4]) ?_
        (by decide) }
    rv_keeps

set_option maxRecDepth 65536 in
/-- The comparison of the first script with the expected start. -/
theorem checkHeight (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stage : Stage p lib H cell (r 2 - 664#64) c r m u heap)
    (found : FirstInput p (r 10) v t i input heap)
    (text : TempScript p H (r 2 - 664#64) script (r 2 - 664#64) heap)
    (u24 : u 24 = r 2 - 504#64) (some : 0 < script.length) (few : script.length ≤ 28)
    (bad : ¬script <+: input → ∀ u o, Refusal .height o →
      Stage p lib H cell (r 2 - 664#64) c r m u heap → u 22 ≤ 28#64 → u 24 = r 2 - 504#64 →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + o, u, heap⟩ post)
    (good : script <+: input → ∀ u, Stage p lib H cell (r 2 - 664#64) c r m u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1224#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 496#64, u, heap⟩ post := by
  have ⟨u2, u8, u9, u18, u19, u20, u21, kept⟩ := stage.regs
  have code := stage.saved.code
  have code' := code .contextualCheckBlock
  have size := text.size
  have object := found.script
  rw [ite_eq_left few] at size
  refine (measure code u18 found).bind ?_
  rintro ⟨_, q, heap⟩ ⟨rfl, same, keeps, q15, q14, q12, d, bytes, q13⟩
  dsimp only at same keeps q15 q14 q12 q13
  subst same
  have regs := stage.regs.keep keeps (by decide)
  have ⟨w2, w8, w9, w18, w19, w20, w21, kept'⟩ := regs
  have w24 := (keeps 24 (by simp)).trans u24
  clear keeps
  have small := text.wrap
  have length := object.small
  have ⟨shown, fixed⟩ := object.object
  rv_run code' 522
  rw [sext_word (by omega)]
  rv_run code' 1178
  rw [toNat_small (by omega), ite_eq_left few]
  rv_run code' 1182
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun less => ?_) fun enough => ?_
  · refine bad (fun yes => ?_) _ _ .short { stage with
      regs := regs.keep (l := [2, 8, 9, 18, 19, 20, 21, 3, 4]) ?_ (by decide) } ?_ ?_
    · have := yes.length_le
      omega
    · rv_keeps
    · simp only [Btcd.RiscV.put, Nat.reduceEqDiff, ↓reduceIte]
      exact BitVec.le_def.mpr (by rw [toNat_small (by omega)]; exact few)
    · rv_fact
  have far := ends_apart (b := r 2 - 664#64) some (by omega)
  rw [show r 2 - 664#64 = r 2 + 18446744073709550952#64 from BitVec.sub_eq_add_neg ..,
    BitVec.add_assoc] at far
  have go (w : Nat → Word) (regs : Regs cell (r 2 - 664#64) r w) (w24 : w 24 = r 2 - 504#64)
      (w22 : w 22 = BitVec.ofNat 64 script.length) (w15 : w 15 = r 2 - 664#64) (w14 : w 14 = d)
      (w11 : w 11 = r 2 - 664#64 + BitVec.ofNat 64 script.length) :
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 560#64, w, heap⟩ post :=
    scan { stage with regs } stack bytes text w24 some few (by omega) w22 w15 w14 w11 bad good
  rv_run code' 544 1196
  rw [up_down (by omega), BitVec.add_comm (BitVec.ofNat 64 script.length)]
  refine leads_branch (fun more => ?_) fun less => ?_
  · obtain ⟨d', _⟩ | ⟨_, ptr⟩ := q13
    · exact absurd more (by omega)
    rv_run code' 548 560
    rw [ite_eq_right (Ne.symm far)]
    refine go _ (regs.keep (l := [2, 8, 9, 18, 19, 20, 21, 3, 4]) ?_ (by decide)) ?_ ?_ ?_ ?_ ?_
    · rv_keeps
    all_goals rv_fact
  · obtain ⟨_, eq⟩ | ⟨d', _⟩ := q13
    · rv_run code' 560
      rw [ite_eq_right far]
      refine go _ (regs.keep (l := [2, 8, 9, 18, 19, 20, 21, 3, 4]) ?_ (by decide)) ?_ ?_ ?_ ?_ ?_
      · rv_keeps
      all_goals rv_fact
      exact eq
    · exact absurd d' (by omega)

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
