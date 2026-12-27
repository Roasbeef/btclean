import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.ScriptPlace
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.TokenWalk
import BtcLean.Impl.ISA.X86.Chain.PushOnly.Frame
import BtcLean.Impl.ISA.X86.Chain.ReadNull
import BtcLean.Impl.ISA.X86.Chain.SizeWords

/-!
# The loop of Core's push-only test on x86-64

`CScript::IsPushOnly(const_iterator)` reads a script token by token. It returns
false at the first opcode above `OP_16` and at a token that cannot be read.

Checked claims:

* `finish`: the end of the function returns the answer.
* `test`: the loop ends when no byte is left.
* `round`: one round reads a push and leaves fewer bytes, or the function
  returns.
* `loop`: the function returns the answer for the whole script.
-/

namespace BtcLean.Impl.ISA.X86.Chain.PushOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt ScriptAt ScriptPlaced changes_frozen walk_empty)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {fs s pc stop ptr : Word} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {bytes rest : List UInt8}

/-- The function at `pc` has returned whether the script has only pushes. -/
abbrev Told (r : Nat → Word) (f : Flags) (m : Memory) (fs pc : Word) (bytes : List UInt8) :
    State → Prop :=
  Returned saved ⟨pc, r, f, m, fs⟩ [(r 4 - 152#64, 152)] fun q _ =>
    q 0 = if isPushOnly bytes then 1#64 else 0#64

/-- The loop has the bytes `rest` in front of it. -/
structure At (p : Permissions) (fs : Word) (r : Nat → Word) (bytes : List UInt8) (stop : Word)
    (m : Memory) (rest : List UInt8) (u : Nat → Word) (heap : Memory) : Prop
    extends Frame p fs r m u heap where
  /-- The script. -/
  u5 : u 5 = r 7
  /-- The place of the opcode. -/
  u3 : u 3 = r 4 - 36#64
  /-- The rest of the script decides. -/
  same : isPushOnly bytes = isPushOnly rest
  /-- The bytes in front. -/
  text : BytesAt (user p) (readLE heap (r 4 - 48#64) 8) rest heap
  /-- They end at the end of the script. -/
  ends : stop = readLE heap (r 4 - 48#64) 8 + BitVec.ofNat 64 rest.length

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem finish (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 152#64, 152)) (top : Shown (reads p) 8 (r 4, 8))
    (frame : Frame p fs r m u heap) (u0 : u 0 = if isPushOnly bytes then 1#64 else 0#64) :
    Leads p lib ⟨coreAMD64IsPushOnlyFromBase + 115#64, u, g, heap, fs⟩
      (Told r f m fs pc bytes) := by
  obtain ⟨code, callees, u4, kept, df', s5, s3, sg, back, changes⟩ := frame
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .isPushOnlyFrom
  x_run code'
  x_run code'
  x_return

set_option maxRecDepth 65536 in
/-- The test of the loop. -/
theorem test (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 152#64, 152))
    (script : ScriptAt (user p) (r 7) bytes m) (place : ScriptPlaced (r 7) s bytes.length m)
    (now : At p fs r bytes (s + BitVec.ofNat 64 bytes.length) m rest u heap)
    {post : State → Prop}
    (empty : rest = [] → ∀ q g, Frame p fs r m q heap →
      Leads p lib ⟨coreAMD64IsPushOnlyFromBase + 110#64, q, g, heap, fs⟩ post)
    (more : rest ≠ [] → ∀ q g,
      At p fs r bytes (s + BitVec.ofNat 64 bytes.length) m rest q heap →
      q 6 = s + BitVec.ofNat 64 bytes.length →
      Leads p lib ⟨coreAMD64IsPushOnlyFromBase + 56#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64IsPushOnlyFromBase + 82#64, u, g, heap, fs⟩ post := by
  obtain ⟨⟨code, callees, u4, kept, df', s5, s3, sg, back, changes⟩, u5, u3, same, text,
    ends⟩ := now
  have small := script.small
  obtain ⟨shown, fixed⟩ := script.object.user
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have none := walk_empty text.room
  have code' := code .isPushOnlyFrom
  generalize cursor : readLE heap (r 4 - 48#64) 8 = ptr at *
  have frame (q : Nat → Word) (q4 : q 4 = u 4) (kept' : Keeps [12, 13, 14, 15] q u)
      (df : Forward q) : Frame p fs r m q heap := by
    constructor
    · exact code
    · exact callees
    all_goals x_fact
  have state (q : Nat → Word) (q4 : q 4 = u 4) (kept' : Keeps [12, 13, 14, 15] q u)
      (df : Forward q) (q5 : q 5 = u 5) (q3 : q 3 = u 3) :
      At p fs r bytes (s + BitVec.ofNat 64 bytes.length) m rest q heap :=
    ⟨frame q q4 kept' df, q5.trans u5, q3.trans u3, same, by rwa [cursor], by rwa [cursor]⟩
  rcases place with ⟨size, le, rfl⟩ | ⟨size, start⟩
  · x_run code' 56 110
    rw [narrow_ofNat, toNat_small32 (by omega), wide_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd le no
    x_run code' 56 110
    rw [ends]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · exact empty (none.mp yes) _ _ (frame _ (by x_fact) (by x_fact) (by x_fact))
    · refine more (fun eq => no (none.mpr eq)) _ _ (state _ (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact)) ends.symm
  · x_run code' 56 110
    rw [narrow_ofNat, toNat_small32 (by omega), wide_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    x_run code' 56 110
    rw [block_size small, BitVec.add_comm _ s, ends]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · refine more (fun eq => Nat.not_le.mpr yes (none.mpr eq)) _ _ (state _ (by x_fact) (by x_fact)
        (by x_fact) (by x_fact) (by x_fact)) ends.symm
    · exact empty (none.mp (Nat.not_lt.mp no)) _ _ (frame _ (by x_fact) (by x_fact) (by x_fact))

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem round (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 152#64, 152)) (top : Shown (reads p) 8 (r 4, 8))
    (limit : rest.length < 2 ^ 31) (some : rest ≠ []) (now : At p fs r bytes stop m rest u heap)
    (u6 : u 6 = stop)
    (next : ∀ tail q g out, tail.length < rest.length → At p fs r bytes stop m tail q out →
      Leads p lib ⟨coreAMD64IsPushOnlyFromBase + 82#64, q, g, out, fs⟩
        (Told r f m fs pc bytes)) :
    Leads p lib ⟨coreAMD64IsPushOnlyFromBase + 56#64, u, g, heap, fs⟩ (Told r f m fs pc bytes) := by
  have finish := fun q g out ok (frame : Frame p fs r m q out) =>
    finish (bytes := bytes) (f := f) (pc := pc) (g := g) host link stack top frame ok
  obtain ⟨⟨code, callees, u4, kept, df', s5, s3, sg, back, changes⟩, u5, u3, same, text,
    ends⟩ := now
  have host' := host
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host'
  have code' := code .isPushOnlyFrom
  generalize cursor : readLE heap (r 4 - 48#64) 8 = ptr at *
  x_run code' 71
  x_call leads_readNull (ptr := ptr) (bytes := rest) host with q out changes' result
  have code' := code .isPushOnlyFrom
  obtain ⟨op, byte, one, opcode, rule⟩ := Core.pushOnly_result result some
  have failed (w : Nat → Word) (g : Flags) (w0 : w 0 = 0#64) (w4 : w 4 = r 4 - 56#64)
      (others : Keeps [12, 13, 14, 15] w r) (df' : Forward w) (no : isPushOnly rest = false) :
      Leads p lib ⟨coreAMD64IsPushOnlyFromBase + 115#64, w, g, out, fs⟩
        (Told r f m fs pc bytes) := by
    refine finish _ _ _ (by rw [w0, same, no]; rfl) ?_
    clear text result rule
    constructor
    · exact code
    · exact callees
    all_goals x_fact
  replace one : q 0 = 0#64 ∨ q 0 = 1#64 := one
  rcases one with zero | one
  · rw [ite_eq_right (by rw [zero]; exact fun h => absurd h.1 (by decide))] at rule
    x_run code' 115
    exact failed _ _ zero (by x_fact) (by x_fact) (by x_fact) rule
  · replace opcode : readLE out (r 4 + 18446744073709551580#64) 4 = BitVec.ofNat 64 op := opcode
    x_run code' 82 144
    x_run code' 82 144
    rw [narrow_ofNat, toInt_small32 (by omega)]
    refine leads_branch (fun large => ?_) fun push => ?_
    · rw [ite_eq_right fun h => by omega] at rule
      x_run code' 115
      exact failed _ _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) rule
    · rw [ite_eq_left ⟨one, by omega⟩] at rule
      obtain ⟨j, pos, fit, cursor', eq⟩ := rule
      replace cursor' : readLE out (r 4 - 48#64) 8 = ptr + word j := by x_fact
      refine next (rest.drop j) _ _ _ (by rw [List.length_drop]; omega) ⟨?_, ?_, ?_, same.trans eq,
        ?_, ?_⟩
      · clear text result eq
        constructor
        · exact code
        · exact callees
        all_goals x_fact
      · x_fact
      · x_fact
      · rw [cursor']
        exact text.drop fit
      · rw [ends, cursor', List.length_drop, word, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.add_sub_cancel' fit]

set_option maxRecDepth 65536 in
/-- The loop returns the answer. -/
theorem loop (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 152#64, 152)) (top : Shown (reads p) 8 (r 4, 8))
    (script : ScriptAt (user p) (r 7) bytes m) (place : ScriptPlaced (r 7) s bytes.length m)
    (limit : rest.length < 2 ^ 31)
    (now : At p fs r bytes (s + BitVec.ofNat 64 bytes.length) m rest u heap) :
    Leads p lib ⟨coreAMD64IsPushOnlyFromBase + 82#64, u, g, heap, fs⟩ (Told r f m fs pc bytes) := by
  generalize size : rest.length = n at limit
  induction n using Nat.strong_induction_on generalizing rest u g heap with
  | _ n ih =>
    refine test host stack script place now (fun empty q g frame => ?_) fun some q g now' q6 => ?_
    · obtain ⟨code, callees, u4, kept, df, s5, s3, sg, back, changes⟩ := frame
      have code' := code .isPushOnlyFrom
      have yes : isPushOnly bytes = true := now.same.trans (by rw [empty, isPushOnly])
      x_run code' 115
      refine finish host link stack top ?_ (by rw [yes]; rfl)
      constructor
      · exact code
      · exact callees
      all_goals x_fact
    · exact round host link stack top (size ▸ limit) some now' q6 fun tail q g out less at_ =>
        ih tail.length (size ▸ less) at_ rfl (by omega)

end BtcLean.Impl.ISA.X86.Chain.PushOnly
