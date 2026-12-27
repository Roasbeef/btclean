import BtcLean.Impl.ISA.RV64.Chain.ScriptFlags.Frame
import BtcLean.Impl.ISA.RV64.Chain.ByteOrder

/-!
  # The script flags of a block in Core on RV64

  `GetBlockScriptFlags` looks up the hash of the block in the map of
  exceptions. Then it adds the flags of the buried deployments by height. The
  result is the word that the check of a script takes.

  Checked claims:
  * `leads_blockScriptFlags`: the function returns the flags of the
    specification.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Script (Flags)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide ScriptFlags

variable {p : Permissions} {lib : Library} {cell a : Word} {m heap : Memory} {r u : Nat → Word}
  {e : Word × BlockHeader} {rest : Branch} {c : ScriptFlagParams} {t : FlagTree}

/-- The flags as an argument. -/
abbrev flagArgument (f : Flags) : Word := (Spend.coreFlagWord f).zeroExtend 64

private theorem signed (f : Flags) :
    (Spend.coreFlagWord f).signExtend 64 = flagArgument f := by
  cases f
  decide +revert +kernel

private theorem default_word : flagArgument ScriptFlagParams.defaultFlags = 133121#64 := by
  decide

/-- Add the flag for strict signatures from its height on. -/
private def strictAt (c : ScriptFlagParams) (h : Nat) (f : Flags) : Flags :=
  { f with derSig := f.derSig || decide (c.derSigHeight ≤ h) }

private theorem strictAt_low {h : Nat} (f : Flags) (less : h < c.derSigHeight) :
    strictAt c h f = f := by
  simp [strictAt, Nat.not_le.mpr less]

private theorem strictAt_high {h : Nat} (f : Flags) (le : c.derSigHeight ≤ h) :
    flagArgument (strictAt c h f) = flagArgument f ||| 4#64 := by
  rw [strictAt, decide_eq_true le, Bool.or_true]
  clear le
  cases f
  decide +revert +kernel

/-- Add the flag for `CHECKLOCKTIMEVERIFY` from its height on. -/
private def lockTimeAt (c : ScriptFlagParams) (h : Nat) (f : Flags) : Flags :=
  { f with checkLockTimeVerify := f.checkLockTimeVerify || decide (c.checkLockTimeVerifyHeight ≤ h)
    }

private theorem lockTimeAt_low {h : Nat} (f : Flags) (less : h < c.checkLockTimeVerifyHeight) :
    lockTimeAt c h f = f := by
  simp [lockTimeAt, Nat.not_le.mpr less]

private theorem lockTimeAt_high {h : Nat} (f : Flags) (le : c.checkLockTimeVerifyHeight ≤ h) :
    flagArgument (lockTimeAt c h f) = flagArgument f ||| 512#64 := by
  rw [lockTimeAt, decide_eq_true le, Bool.or_true]
  clear le
  cases f
  decide +revert +kernel

/-- Add the flag for `CHECKSEQUENCEVERIFY` from its height on. -/
private def sequenceAt (c : ScriptFlagParams) (h : Nat) (f : Flags) : Flags :=
  { f with checkSequenceVerify := f.checkSequenceVerify || decide (c.checkSequenceVerifyHeight ≤ h)
    }

private theorem sequenceAt_low {h : Nat} (f : Flags) (less : h < c.checkSequenceVerifyHeight) :
    sequenceAt c h f = f := by
  simp [sequenceAt, Nat.not_le.mpr less]

private theorem sequenceAt_high {h : Nat} (f : Flags) (le : c.checkSequenceVerifyHeight ≤ h) :
    flagArgument (sequenceAt c h f) = flagArgument f ||| 1024#64 := by
  rw [sequenceAt, decide_eq_true le, Bool.or_true]
  clear le
  cases f
  decide +revert +kernel

/-- Add the flag for null dummies from its height on. -/
private def dummyAt (c : ScriptFlagParams) (h : Nat) (f : Flags) : Flags :=
  { f with nullDummy := f.nullDummy || decide (c.segwitHeight ≤ h) }

private theorem dummyAt_low {h : Nat} (f : Flags) (less : h < c.segwitHeight) :
    dummyAt c h f = f := by
  simp [dummyAt, Nat.not_le.mpr less]

private theorem dummyAt_high {h : Nat} (f : Flags) (le : c.segwitHeight ≤ h) :
    flagArgument (dummyAt c h f) = flagArgument f ||| 16#64 := by
  rw [dummyAt, decide_eq_true le, Bool.or_true]
  clear le
  cases f
  decide +revert +kernel

/-- The function has returned the flags `f`. -/
private abbrev Told (r : Nat → Word) (m : Memory) (f : Flags) : State → Prop :=
  Returned ⟨coreRV64GetBlockScriptFlagsBase, r, m⟩ [(r 2 - 4176#64, 4176)] fun q _ =>
    q 10 = flagArgument f

/-- A comparison of two heights. -/
private theorem compare {k h : Nat} {x y : Word} {s : Nat → Word} {post : State → Prop}
    (one : h < 2 ^ 31) (two : k < 2 ^ 31) (low : h < k → Leads p lib ⟨x, s, heap⟩ post)
    (high : k ≤ h → Leads p lib ⟨y, s, heap⟩ post) :
    Leads p lib ⟨if (BitVec.ofNat 64 h).toInt < (BitVec.ofNat 64 k).toInt then x else y, s, heap⟩
      post := by
  rw [toInt_small (by omega), toInt_small (by omega)]
  split_ifs with less
  · exact low (by omega)
  · exact high (by omega)

/-- The frame does not hold the registers for temporary values. -/
local macro "refill" : tactic => `(tactic| (constructor <;> rv_fact))

set_option hygiene false in
/-- A step that compares the height and adds a flag. -/
local macro "height_step" next:num goal:ident f:ident low:ident high:ident : tactic => `(tactic| (
  have frame' := frame
  obtain ⟨host, code, still, entry, params, link, stack, u2, u9, u19, u20, u21, u22, kept, s1, s8,
    s9, s18, s19, s20, s21, s22, sg, changes⟩ := frame'
  have small := entry.small
  have params' := params
  obtain ⟨⟨shown, fixed⟩, -, -, -, -, ⟨high1, high2, high3, high4⟩, value1, value2, value3,
    value4⟩ := params'
  have code' := code .getBlockScriptFlags
  rv_run code' $next
  rw [narrow_ofNat, signed_small (by assumption)]
  refine compare small (by assumption) (fun less => ?_) fun le => ?_
  · refine $goal (f := $f c rest.length f) (cell := cell) (e := e) (rest := rest) (a := a) (c := c)
      (t := t) ?_ ?_ ?_
    · refill
    · rw [$low _ less]
      rv_fact
    · rv_fact
  · rv_run code' $next
    refine $goal (f := $f c rest.length f) (cell := cell) (e := e) (rest := rest) (a := a) (c := c)
      (t := t) ?_ ?_ ?_
    · refill
    · rw [$high _ le]
      rv_fact
    · rv_fact))

section
variable {f : Flags} (frame : Frame p lib cell r m e rest a c t u heap)

include frame

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish (u10 : u 10 = flagArgument f)
    (_ : u 15 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreRV64GetBlockScriptFlagsBase + 168#64, u, heap⟩ (Told r m f) := by
  obtain ⟨host, code, -, -, -, link, stack, u2, u9, u19, u20, u21, u22, kept, s1, s8, s9, s18, s19,
    s20, s21, s22, sg, changes⟩ := frame
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := host
  have code' := code .getBlockScriptFlags
  rv_run code'
  rv_run code'
  rv_return

set_option maxRecDepth 65536 in
/-- The step for the null dummy rule. -/
private theorem segwit (u10 : u 10 = flagArgument f) (u15 : u 15 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreRV64GetBlockScriptFlagsBase + 156#64, u, heap⟩
      (Told r m (dummyAt c rest.length f)) := by
  height_step 168 finish dummyAt dummyAt_low dummyAt_high

set_option maxRecDepth 65536 in
/-- The step for `CHECKSEQUENCEVERIFY`. -/
private theorem sequence (u10 : u 10 = flagArgument f) (u15 : u 15 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreRV64GetBlockScriptFlagsBase + 144#64, u, heap⟩
      (Told r m (dummyAt c rest.length (sequenceAt c rest.length f))) := by
  height_step 156 segwit sequenceAt sequenceAt_low sequenceAt_high

set_option maxRecDepth 65536 in
/-- The step for `CHECKLOCKTIMEVERIFY`. -/
private theorem lockTime (u10 : u 10 = flagArgument f) (u15 : u 15 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreRV64GetBlockScriptFlagsBase + 132#64, u, heap⟩
      (Told r m (dummyAt c rest.length (sequenceAt c rest.length (lockTimeAt c rest.length f)))) :=
      by
  height_step 144 sequence lockTimeAt lockTimeAt_low lockTimeAt_high

set_option maxRecDepth 65536 in
/-- The step for strict signatures. -/
private theorem strict (u10 : u 10 = flagArgument f) (u15 : u 15 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreRV64GetBlockScriptFlagsBase + 120#64, u, heap⟩
      (Told r m (c.addBuried rest.length f)) := by
  change Leads _ _ _ (Told r m (dummyAt c rest.length (sequenceAt c rest.length
    (lockTimeAt c rest.length (strictAt c rest.length f)))))
  height_step 132 lockTime strictAt strictAt_low strictAt_high

set_option maxRecDepth 65536 in
/-- The steps for the buried deployments. -/
private theorem heights (u10 : u 10 = flagArgument f) :
    Leads p lib ⟨coreRV64GetBlockScriptFlagsBase + 116#64, u, heap⟩
      (Told r m (c.addBuried rest.length f)) := by
  have frame' := frame
  obtain ⟨host, code, still, entry, params, link, stack, u2, u9, u19, u20, u21, u22, kept, s1, s8,
    s9, s18, s19, s20, s21, s22, sg, changes⟩ := frame'
  obtain ⟨⟨shown, fixed⟩, -, -, small, -, -, -, height, -⟩ := frame.entry
  have code' := code .getBlockScriptFlags
  rv_run code' 120
  rw [narrow_ofNat, signed_small small]
  refine strict (cell := cell) (e := e) (rest := rest) (a := a) (c := c) (t := t) ?_ ?_ ?_
  · refill
  all_goals rv_fact

omit frame in
/-- A null pointer leads to the empty tree. -/
private theorem root_nil {w : FlagTree} (host : Host p lib cell heap)
    (nodes : w.At p (a + 48#64) m) (zero : w.root = 0#64) : w = .nil := by
  cases w with
  | nil => rfl
  | node b key flags left right =>
    have shown := nodes.1.given.shown
    exact absurd zero (host.live (a := b) (by region))

/-- What follows the search. -/
private abbrev After (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (e : Word × BlockHeader) (rest : Branch) (a : Word) (c : ScriptFlagParams) (t : FlagTree)
    (best : Option FlagRow) (post : State → Prop) : Prop :=
  ∀ v heap, Frame p lib cell r m e rest a c t v heap → FlagTree.Best p (a + 48#64) best (v 18) m →
    Leads p lib ⟨coreRV64GetBlockScriptFlagsBase + 86#64, v, heap⟩ post

omit frame in
set_option maxRecDepth 65536 in
/-- The search in the map. -/
private theorem search {post : State → Prop} {best : Option FlagRow} {w : FlagTree}
    (moves : lib.Covers (moveLibrary p)) (more : w ≠ .nil)
    (nodes : w.At p (a + 48#64) m) (u8 : u 8 = w.root)
    (found : FlagTree.Best p (a + 48#64) best (u 18) m)
    (frame : Frame p lib cell r m e rest a c t u heap)
    (after : After p lib cell r m e rest a c t (w.lower e.2.hash best) post) :
    Leads p lib ⟨coreRV64GetBlockScriptFlagsBase + 58#64, u, heap⟩ post := by
  induction w generalizing best u heap with
  | nil => exact absurd rfl more
  | node b key flags left right one two =>
    obtain ⟨host, code, still, entry, params, link, stack, u2, u9, u19, u20, u21, u22, kept, s1,
      s8, s9, s18, s19, s20, s21, s22, sg, changes⟩ := frame
    obtain ⟨row, l, g, lefts, rights⟩ := nodes
    obtain ⟨h, pointer, text⟩ := entry.hash
    have less := fun v order => order_rank (v := v) (n := 32) order (row.frozen still).key
      (text.frozen still).same key.length_val e.2.hash.length_val
    obtain ⟨⟨shown, fixed⟩, -, -, -⟩ := id row
    obtain ⟨⟨hashShown, hashFixed⟩, -, -⟩ := text
    rw [show e.2.hash.bytes.length = 32 from e.2.hash.length_val] at hashShown hashFixed
    have here : u 9 = h := u9.symm.trans pointer
    rw [FlagTree.root] at u8
    obtain ⟨-, -, -, guard, guardFixed, keep, -, -⟩ := id host
    have code' := code .getBlockScriptFlags
    rv_run code' 58
    rv_call leads_compare (al := 8) with q heap' changes' order
    have less := less _ order
    have code' := code .getBlockScriptFlags
    rv_run code' 58 86 210
    refine leads_branch (fun low => ?_) fun high => ?_
    · rw [FlagTree.lower, ite_eq_left (less.mp low)] at after
      rv_run code' 58 86 210
      refine leads_branch (fun zero => ?_) fun next => ?_
      · rw [root_nil host rights zero] at after
        rv_run code' 86
        refine after _ _ ?_ ?_
        · refill
        · rv_fact
          exact found
      · refine two (best := best) (by rintro rfl; exact next rfl) rights ?_ ?_ ?_ after
        · rv_fact
        · rv_fact
          exact found
        · refill
    · rw [FlagTree.lower, ite_eq_right (mt less.mpr high)] at after
      rv_run code' 58 86 210
      refine leads_branch (fun zero => ?_) fun next => ?_
      · rw [root_nil host lefts zero] at after
        refine after _ _ ?_ ?_
        · refill
        · exact ⟨rfl, row⟩
      · refine one (best := some (b, key, flags)) (by rintro rfl; exact next rfl) lefts ?_ ?_ ?_
          after
        · rv_fact
        · exact ⟨rfl, row⟩
        · refill

set_option maxRecDepth 65536 in
/-- The flags of a block that is not an exception. -/
private theorem usual :
    Leads p lib ⟨coreRV64GetBlockScriptFlagsBase + 200#64, u, heap⟩
      (Told r m (c.addBuried rest.length ScriptFlagParams.defaultFlags)) := by
  have frame' := frame
  obtain ⟨host, code, still, entry, params, link, stack, u2, u9, u19, u20, u21, u22, kept, s1, s8,
    s9, s18, s19, s20, s21, s22, sg, changes⟩ := frame'
  have code' := code .getBlockScriptFlags
  rv_run code' 116
  refine heights (cell := cell) (e := e) (rest := rest) (a := a) (c := c) (t := t) ?_ ?_
  · refill
  · rv_fact
    exact default_word.symm

set_option maxRecDepth 65536 in
/-- The found entry is the one of the block or a later one. -/
private theorem decided {d : FlagRow} (u18 : u 18 = d.1)
    (row : FlagTree.RowAt p (a + 48#64) d m)
    (less : (u 10).toInt < 0 ↔ rank e.2.hash.bytes < rank d.2.1.bytes) :
    Leads p lib ⟨coreRV64GetBlockScriptFlagsBase + 108#64, u, heap⟩
      (Told r m (c.addBuried rest.length
        ((FlagTree.found e.2.hash d).getD ScriptFlagParams.defaultFlags))) := by
  have frame' := frame
  obtain ⟨host, code, still, entry, params, link, stack, u2, u9, u19, u20, u21, u22, kept, s1, s8,
    s9, s18, s19, s20, s21, s22, sg, changes⟩ := frame'
  obtain ⟨⟨shown, fixed⟩, -, -, value⟩ := row
  have code' := code .getBlockScriptFlags
  rv_run code' 116 200
  refine leads_branch (fun low => ?_) fun high => ?_
  · rw [FlagTree.found, ite_eq_left (less.mp low), Option.getD_none]
    exact usual frame
  · rw [FlagTree.found, ite_eq_right (mt less.mpr high), Option.getD_some]
    rv_run code' 116 200
    refine heights (cell := cell) (e := e) (rest := rest) (a := a) (c := c) (t := t) ?_ ?_
    · refill
    · rv_fact
      exact signed _

omit frame in
set_option maxRecDepth 65536 in
/-- The end of the search. -/
private theorem choose {best : Option FlagRow} (moves : lib.Covers (moveLibrary p)) :
    After p lib cell r m e rest a c t best (Told r m (c.addBuried rest.length
      ((best.bind (FlagTree.found e.2.hash)).getD ScriptFlagParams.defaultFlags))) := by
  intro u heap frame found
  have frame' := frame
  obtain ⟨host, code, still, entry, params, link, stack, u2, u9, u19, u20, u21, u22, kept, s1, s8,
    s9, s18, s19, s20, s21, s22, sg, changes⟩ := frame'
  have code' := code .getBlockScriptFlags
  cases best with
  | none =>
    have found : u 18 = a + 48#64 := found
    rv_run code' 116 200
    rw [Option.bind_none, Option.getD_none]
    exact usual frame
  | some d =>
    obtain ⟨found, row⟩ := found
    obtain ⟨h, pointer, text⟩ := entry.hash
    have less := fun v order => order_rank (v := v) (n := 32) order (text.frozen still).same
      (row.frozen still).key e.2.hash.length_val d.2.1.length_val
    obtain ⟨⟨shown, fixed⟩, off, -, value⟩ := id row
    obtain ⟨⟨hashShown, hashFixed⟩, -, -⟩ := text
    rw [show e.2.hash.bytes.length = 32 from e.2.hash.length_val] at hashShown hashFixed
    have here : u 9 = h := u9.symm.trans pointer
    obtain ⟨-, -, -, guard, guardFixed, keep, -, -⟩ := id host
    rv_run code' 116 200
    refine leads_branch (fun same => absurd same.symm off) fun _ => ?_
    rv_run code' 116 200
    rv_call leads_compare (al := 1) (be := 8) with q heap' changes' order
    rw [Option.bind_some]
    refine decided (cell := cell) (e := e) (rest := rest) (a := a) (c := c) (t := t) ?_ ?_ row
      (less _ order)
    · refill
    · rv_fact

end

set_option maxRecDepth 65536 in
/-- `GetBlockScriptFlags` of the block at A0 and the chain manager at A1
returns the flags of the block. -/
theorem leads_blockScriptFlags {x : BlockHeader} (host : Host p lib cell m)
    (code : Linked p CoreConnectRV64.image m) (moves : lib.Covers (moveLibrary p))
    (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4176#64, 4176))
    (entry : EntryAt p (r 10) x rest m) (manager : Given p 8 (r 11 + 1832#64, 8))
    (pointer : readLE m (r 11 + 1832#64) 8 = a) (params : FlagParamsAt p a c t m) :
    Leads p lib ⟨coreRV64GetBlockScriptFlagsBase, r, m⟩
      (Returned ⟨coreRV64GetBlockScriptFlagsBase, r, m⟩ [(r 2 - 4176#64, 4176)] fun q _ =>
        q 10 = flagArgument (c.blockScriptFlags rest.length x.hash)) := by
  have still : Frozen p m m := .refl
  have entry' := fun _ : Unit => entry
  have params' := fun _ : Unit => params
  have nodes' := fun _ : Unit => params.tree
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := id host
  obtain ⟨⟨shown, fixed⟩, -, -, -, ⟨b, hash, ⟨⟨hashShown, -⟩, -, -⟩⟩, -, -, -, -⟩ := id entry
  rw [show x.hash.bytes.length = 32 from x.hash.length_val] at hashShown
  have live : b ≠ 0#64 := host.live (by region)
  obtain ⟨managerShown, managerFixed⟩ := manager
  obtain ⟨⟨paramsShown, paramsFixed⟩, root, nodes, -⟩ := id params
  have code' := code .getBlockScriptFlags
  rv_run code' 58 200
  refine leads_branch (fun none => absurd none live) fun _ => ?_
  rv_run code' 58 200
  refine leads_branch (fun zero => ?_) fun more => ?_
  · have value : c.blockScriptFlags rest.length x.hash =
        c.addBuried rest.length ScriptFlagParams.defaultFlags := by
      rw [ScriptFlagParams.blockScriptFlags, ← params.same, root_nil host nodes zero]
      rfl
    rw [value]
    refine usual (cell := cell) (e := (r 10, x)) (rest := rest) (a := a) (c := c) (t := t) ?_
    refill
    · exact entry' ()
    · exact params' ()
  · have goal : After p lib cell r m (r 10, x) rest a c t (t.lower x.hash none)
        (Told r m (c.addBuried rest.length (((t.lower x.hash none).bind
          (FlagTree.found x.hash)).getD ScriptFlagParams.defaultFlags))) := choose moves
    have some : t ≠ .nil := by
      rintro rfl
      exact more rfl
    rw [ScriptFlagParams.blockScriptFlags, ← params.same, FlagTree.lookup_lower params.sorted]
    rv_run code' 58
    refine search (cell := cell) (e := (r 10, x)) (rest := rest) (a := a) (c := c) (t := t)
      (best := none) moves some (nodes' ()) ?_ ?_ ?_ goal
    · rv_fact
    · rv_fact
      rfl
    · refill
      · exact entry' ()
      · exact params' ()

end BtcLean.Impl.ISA.RV64.Chain
