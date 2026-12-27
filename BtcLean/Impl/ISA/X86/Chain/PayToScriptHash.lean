import BtcLean.Impl.ISA.BlockImages.CoreConnectAMD64
import BtcLean.Impl.ISA.X86.Chain.NarrowRun
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.SizeWords
import BtcLean.Script.SigOps.PayToScriptHash

/-!
  # The pay-to-script-hash test in Core's block validation on x86-64

  `CScript::IsPayToScriptHash` compares the length and three bytes of a script.
  The script may be one that the program can write, as long as it lies outside
  the stack of the call.

  Checked claims:
  * `leads_isPayToScriptHash`: the function returns one exactly for the scripts
    of the specified template.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ScriptAt SeenAt Spells)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r u : Nat → Word} {f g : Flags}
  {heap : Memory} {bytes : List UInt8}

set_option maxRecDepth 65536 in
private theorem finish (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image heap)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 8 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (u4 : u 4 = r 4 - 24#64) (kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r)
    (sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8)
    (changes : Changes [(r 4 - 24#64, 24)] m heap) {ok : Bool}
    (u0 : (u 0).setWidth 8 = if ok then 1#8 else 0#8) :
    Leads p lib ⟨coreAMD64IsPayToScriptHashBase + 37#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64IsPayToScriptHashBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        (q 0).setWidth 8 = if ok then 1#8 else 0#8) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .isPayToScriptHash
  x_run code'
  x_run code'
  x_return
  exact u0

/-- The three bytes that decide the template. -/
private theorem template (size : bytes.length = 23) : isPayToScriptHash bytes =
    (decide (bytes[0].toBitVec = 169#8) && decide (bytes[1].toBitVec = 20#8) &&
      decide (bytes[22].toBitVec = 135#8)) := by
  have byte (x : UInt8) (v : BitVec 8) : decide (x.toBitVec = v) = (x == ⟨v⟩) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, ← UInt8.toBitVec_inj]
  rw [byte, byte, byte]
  simp [isPayToScriptHash, size]

/-- A script of another length is not the template. -/
private theorem other (size : bytes.length ≠ 23) :
    (0#64).setWidth 8 = if isPayToScriptHash bytes then 1#8 else 0#8 := by
  rw [isPayToScriptHash, beq_eq_false_iff_ne.mpr size]
  rfl

/-- One byte of a string. -/
theorem spelled_byte {a : Word} (same : Spells a bytes m) {i : Nat} (lt : i < bytes.length) :
    readLE m (a + BitVec.ofNat 64 i) 1 = bytes[i].toBitVec.setWidth 64 := by
  have := same i lt
  rw [readByte]
  rw [word] at this
  rw [this]

set_option maxRecDepth 65536 in
private theorem compare (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image heap)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 8 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (u4 : u 4 = r 4 - 24#64) (kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r)
    (sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8)
    (changes : Changes [(r 4 - 24#64, 24)] m heap) (size : bytes.length = 23)
    (shown : Shown (reads p) 1 (u 7, 23)) (same : Spells (u 7) bytes heap) :
    Leads p lib ⟨coreAMD64IsPayToScriptHashBase + 72#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64IsPayToScriptHashBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        (q 0).setWidth 8 = if isPayToScriptHash bytes then 1#8 else 0#8) := by
  have first := spelled_byte same (i := 0) (by omega)
  have second := spelled_byte same (i := 1) (by omega)
  have last := spelled_byte same (i := 22) (by omega)
  rw [BitVec.add_zero] at first
  generalize u7 : u 7 = data at shown same first second last
  rw [template size]
  have code' := code .isPayToScriptHash
  x_run code' 37 35
  refine leads_branch (fun one => ?_) fun no => ?_
  · x_run code' 37 35
    refine leads_branch (fun two => ?_) fun no => ?_
    · x_run code' 37
      refine finish host code link df stack top ?_ ?_ sg changes ?_
      · x_fact
      · x_fact
      · simp only [↓readPut, blend_read_8, one, two, decide_true, Bool.true_and, decide_eq_true_eq]
    · x_run code' 37
      refine finish host code link df stack top ?_ ?_ sg changes ?_
      · x_fact
      · x_fact
      · rw [decide_eq_false no, Bool.and_false, Bool.false_and]
        rfl
  · x_run code' 37
    refine finish host code link df stack top ?_ ?_ sg changes ?_
    · x_fact
    · x_fact
    · rw [decide_eq_false no, Bool.false_and, Bool.false_and]
      rfl

set_option maxRecDepth 65536 in
private theorem fixed_script (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 8 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (script : ScriptAt (user p) (r 7) bytes m) :
    Leads p lib ⟨coreAMD64IsPayToScriptHashBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64IsPayToScriptHashBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        (q 0).setWidth 8 = if isPayToScriptHash bytes then 1#8 else 0#8) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨object, small, data, stored, text⟩ := script
  obtain ⟨shown, fixed⟩ := object.user
  obtain ⟨textShown, textFixed⟩ := text.given.user
  have code' := code .isPayToScriptHash
  rcases stored with ⟨size, short, rfl⟩ | ⟨size, start⟩
  · replace size : readLE m (r 7 + 28#64) 4 = BitVec.ofNat 64 bytes.length := size
    x_run code' 72 35
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    x_run code' 72 35
    refine leads_branch (fun yes => ?_) fun no => ?_
    · replace yes := (same_word (by omega) (by decide)).mp yes
      refine compare host code link df stack top ?_ ?_ ?_ ?_ yes
        (yes ▸ textShown) text.same
      all_goals x_fact
    · replace no := mt (same_word (by omega) (by decide)).mpr no
      x_run code' 37
      refine finish host code link df stack top ?_ ?_ ?_ ?_ (other ?_)
      · x_fact
      · x_fact
      · x_fact
      · x_fact
      · omega
  · replace size : readLE m (r 7 + 28#64) 4 = BitVec.ofNat 64 (bytes.length + 29) := size
    x_run code' 72 35
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    x_run code' 72 35
    refine leads_branch (fun yes => ?_) fun no => ?_
    · replace size : bytes.length = 23 := by
        have := (same_word (by omega) (by decide)).mp yes
        omega
      x_run code' 72
      refine compare host code link df stack top ?_ ?_ ?_ ?_ size
        (size ▸ textShown) text.same
      all_goals x_fact
    · replace no := mt (same_word (by omega) (by decide)).mpr no
      x_run code' 37
      refine finish host code link df stack top ?_ ?_ ?_ ?_ (other ?_)
      · x_fact
      · x_fact
      · x_fact
      · x_fact
      · omega

/-- `CScript::IsPayToScriptHash` decides the template. -/
theorem leads_isPayToScriptHash (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 8 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (script : SeenAt (user p) (r 4 - 24#64, 24) (r 7) bytes m) :
    Leads p lib ⟨coreAMD64IsPayToScriptHashBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64IsPayToScriptHashBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        (q 0).setWidth 8 = if isPayToScriptHash bytes then 1#8 else 0#8) :=
  leads_seen host code stack fun _ _ host code stack wider same =>
    fixed_script host code link df stack (wider top) (same script)

end BtcLean.Impl.ISA.X86.Chain
