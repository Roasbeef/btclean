import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.TempScript
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Compare
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Refusal
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The check of the first script in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `checkHeight`: the function continues only if the first script starts with the expected bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt TempScript ends_apart shown_slice)
open BtcLean.Impl.ISA.RV64.Chain.ContextBlock (FirstInput)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs n v t i d : Word} {c : Nat}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {script input : List UInt8}
  {post : State → Prop}

/-- The continuation of a failed check. -/
abbrev Differs (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word) (c : Nat)
    (r : Nat → Word) (m heap : Memory) (script input : List UInt8) (post : State → Prop) : Prop :=
  ¬script <+: input → ∀ n u g o, Refusal .height o → Stage p H fs n c r m u heap →
    u 13 = BitVec.ofNat 64 script.length → u 14 = r 4 - 440#64 →
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + o, u, g, heap, fs⟩ post

/-- The continuation of a successful check. -/
abbrev Agrees (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word) (c : Nat)
    (r : Nat → Word) (m heap : Memory) (script input : List UInt8) (post : State → Prop) : Prop :=
  script <+: input → ∀ n u g, Stage p H fs n c r m u heap →
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1669#64, u, g, heap, fs⟩ post

set_option maxRecDepth 65536 in
/-- The byte loop and the test after it. -/
private theorem scan (stage : Stage p H fs n c r m u heap)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (bytes : BytesAt (user p) d input heap)
    (text : TempScript (user p) H (r 4 - 616#64) script (r 4 - 616#64) heap)
    (u14 : u 14 = r 4 - 440#64) (some : 0 < script.length) (few : script.length ≤ 28)
    (enough : script.length ≤ input.length) (u13 : u 13 = BitVec.ofNat 64 script.length)
    (u3 : u 3 = r 4 - 616#64) (u0 : u 0 = d)
    (u2 : u 2 = r 4 - 616#64 + BitVec.ofNat 64 script.length)
    (bad : Differs p lib H fs c r m heap script input post)
    (good : Agrees p lib H fs c r m heap script input post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1761#64, u, g, heap, fs⟩ post := by
  have code := stage.saved.code
  have code' := code .contextualCheckBlock
  have ⟨_, w4, w5, w12, df⟩ := stage.regs
  have own : Shown (reads p) 1 (r 4 - 616#64, script.length) := by
    have whole : Owned (reads p) (writes p) 8 (r 4 - 616#64, 32) := by region
    have := shown_slice whole.toShown (o := 0) (k := script.length) (by omega)
    rwa [BitVec.add_zero] at this
  rcases script with _ | ⟨x, xs⟩
  · exact absurd some (by simp)
  rcases input with _ | ⟨y, ys⟩
  · exact absurd enough (by simp)
  rw [List.length_cons, List.length_cons] at enough
  rw [List.length_cons] at few
  refine (compareBytes code own bytes.given.shown text.same bytes.same (by omega) (by omega) u3 u0
    u2).bind ?_
  rintro ⟨_, q, g, fin, _⟩ ⟨same, rfl, keeps, out⟩
  dsimp only at same keeps out
  subst same
  have regs : Regs (q 3) r q := ⟨rfl, (keeps 4 (by simp)).trans w4, (keeps 5 (by simp)).trans w5,
    (keeps 12 (by simp)).trans w12, by unfold Forward; rw [keeps 48 (by simp)]; exact df⟩
  have q13 := (keeps 13 (by simp)).trans u13
  rcases out with ⟨pc, no⟩ | ⟨pc, yes⟩
  · subst pc
    exact bad no _ _ _ _ .differs { stage with regs } q13 ((keeps 14 (by simp)).trans u14)
  · subst pc
    clear keeps w4 w5 w12 df u13 u14 u3 u0 u2
    have ⟨_, w4, w5, w12, df⟩ := regs
    x_run code' 1669
    rw [List.length_cons, narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun _ => ?_) fun more => absurd few more
    exact good yes _ _ _ { stage with regs := ⟨rfl, by x_fact, by x_fact, by x_fact, by x_fact⟩ }

set_option maxRecDepth 65536 in
/-- The comparison of the first script with the expected start. -/
theorem checkHeight (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stage : Stage p H fs (r 4 - 616#64) c r m u heap)
    (found : FirstInput (user p) (r 7) v t i input heap)
    (text : TempScript (user p) H (r 4 - 616#64) script (r 4 - 616#64) heap)
    (u14 : u 14 = r 4 - 440#64) (some : 0 < script.length) (few : script.length ≤ 28)
    (bad : Differs p lib H fs c r m heap script input post)
    (good : Agrees p lib H fs c r m heap script input post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1460#64, u, g, heap, fs⟩ post := by
  have ⟨u3, u4, u5, u12, df⟩ := stage.regs
  have code := stage.saved.code
  have code' := code .contextualCheckBlock
  have size := text.size
  have small := text.wrap
  rw [ite_eq_left few, show r 4 - 616#64 + 28#64 = r 4 - 588#64 from by bv_omega] at size
  have ⟨given1, first, given2, tx, given3, start, object⟩ := found
  have ⟨given4, short, d, stored, bytes⟩ := object
  have ⟨shown1, fixed1⟩ := given1.user
  have ⟨shown2, fixed2⟩ := given2.user
  have ⟨shown3, fixed3⟩ := given3.user
  have ⟨shown4, fixed4⟩ := given4.user
  have go (w : Nat → Word) (g : Flags) (w3 : w 3 = r 4 - 616#64) (w4 : w 4 = r 4 - 808#64)
      (w5 : w 5 = r 6) (w12 : w 12 = r 7) (df : Forward w) (w14 : w 14 = r 4 - 440#64)
      (w13 : w 13 = BitVec.ofNat 64 script.length) (w0 : w 0 = d)
      (w2 : w 2 = r 4 - 616#64 + BitVec.ofNat 64 script.length)
      (enough : script.length ≤ input.length) :
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1761#64, w, g, heap, fs⟩ post :=
    scan { stage with regs := ⟨w3, w4, w5, w12, df⟩ } stack bytes text w14 some few enough w13 w3
      w0 w2 bad good
  have wide {k : Nat} (lt : k < 2 ^ 32) :
      ((BitVec.ofNat 64 k).setWidth 32).setWidth 64 = BitVec.ofNat 64 k := by
    rw [narrow_ofNat, wide_small lt]
  have value {k : Nat} (lt : k < 2 ^ 32) : ((BitVec.ofNat 64 k).setWidth 32).toNat = k := by
    rw [narrow_ofNat, toNat_small32 lt]
  have less : (BitVec.ofNat 64 (input.length + 29)).setWidth 32 - 29#32 =
      (BitVec.ofNat 64 input.length).setWidth 32 := by
    clear * -
    bv_omega
  have far := ends_apart (b := r 4 - 616#64) some (by omega)
  rw [show r 4 - 616#64 = r 4 + 18446744073709551000#64 from BitVec.sub_eq_add_neg ..,
    BitVec.add_comm] at far
  rcases stored with ⟨total, inner, place⟩ | ⟨total, ptr⟩
  · replace total : readLE heap (i + 40#64 + 28#64) 4 = .ofNat 64 input.length := total
    x_run code'
    rw [value (by omega), wide (by omega), wide (by omega)]
    refine leads_branch (fun more => absurd more (by omega)) fun _ => ?_
    x_run code'
    rw [value (by omega)]
    refine leads_branch (fun _ => ?_) fun more => absurd few more
    x_run code' 1928
    rw [value (by omega), value (by omega)]
    refine leads_branch (fun short => ?_) fun enough => ?_
    · refine bad (fun yes => absurd yes.length_le (by omega)) _ _ _ _ .short { stage with
        regs := ⟨u3, u4, u5, u12, df⟩ } ?_ ?_
      all_goals x_fact
    x_run code' 1761
    rw [wide (by omega), ite_eq_right far]
    refine go _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
    case refine_9 =>
      x_fact
      rw [BitVec.add_comm, BitVec.add_assoc]
    all_goals x_fact
  · replace total : readLE heap (i + 40#64 + 28#64) 4 = .ofNat 64 (input.length + 29) := total
    x_run code'
    rw [value (by omega), wide (by omega), wide (by omega)]
    refine leads_branch (fun _ => ?_) fun less => absurd less (by omega)
    x_run code'
    rw [value (by omega), less]
    refine leads_branch (fun more => absurd more (by omega)) fun _ => ?_
    x_run code' 1928
    rw [value (by omega), value (by omega)]
    refine leads_branch (fun short => ?_) fun enough => ?_
    · refine bad (fun yes => absurd yes.length_le (by omega)) _ _ _ _ .short { stage with
        regs := ⟨u3, u4, u5, u12, df⟩ } ?_ ?_
      all_goals x_fact
    x_run code' 1761
    rw [wide (by omega), ite_eq_right far]
    refine go _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
    case refine_9 =>
      x_fact
      rw [BitVec.add_comm, BitVec.add_assoc]
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
