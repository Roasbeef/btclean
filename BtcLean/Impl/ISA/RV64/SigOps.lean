import BtcLean.Impl.ISA.RV64.SigOpLoop
import BtcLean.Impl.ISA.Core.CounterContext

/-!
  # The RV64 signature counter

  The initial cursor depends on the storage mode. The saved guard
  and register spills lie above the writable part of the
  counter frame. This lets the reader run on arbitrary script suffixes
  while keeping the return path intact.

  Checked claims:
  * The linked counter returns the low word of sigOpCount from the
    pinned entry, under the stated input and frame conditions.
  * The result is the natural count under the worst-case size bound.
  * The counter restores the caller. At return every read outside
    the two frames retains its entry value.
  * A supplied map checks the counter and each nested reader call.
-/

namespace BtcLean.Impl.ISA.RV64.SigOps

open BtcLean.Impl.ISA.Scan (Framed read_eight)
open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)

set_option maxRecDepth 8192

variable {bytes : List UInt8} {p stop base sp guard : Word} {m out : Memory}
  {r : Nat → Word} {accurate : Bool}

/-- The nested call uses 112 more bytes below the counter's 128-byte frame. -/
abbrev Input (base sp guard : Word) (r : Nat → Word) (m : Memory)
    (p stop : Word) (bytes : List UInt8) : Prop :=
  Context sp 112 128 m base coreRV64SigOps (target base) coreRV64GetOp
    (r 10) p stop guard bytes

/-- The full RV64 result, preserved registers and frame at the caller. -/
def Returned (r : Nat → Word) (m : Memory) (value : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = value ∧
    Framed m t.mem (r 2 - 240) 240

private def spills (sp guard : Word) (r : Nat → Word) (m : Memory) : Memory :=
  [(56, r 23), (24, readLE m guard 8), (64, r 22), (40, r 25), (120, r 1), (112, r 8),
    (104, r 9), (96, r 18), (88, r 19), (80, r 20), (72, r 21), (48, r 24)].foldl
    (fun heap field => store64 heap (sp + field.1) field.2) m

private def save (sp guard p : Word) (r : Nat → Word) (m : Memory) : Memory :=
  store64 (spills sp guard r m) (sp + 16) p

private theorem saved (sp guard : Word) (r : Nat → Word) (m : Memory) :
    Framed m (spills sp guard r m) sp 128 := by
  simp only [spills, List.foldl_cons, List.foldl_nil, store64]
  iterate 12
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

private theorem framed (sp guard p : Word) (r : Nat → Word) (m : Memory) :
    Framed m (save sp guard p r m) sp 128 :=
  Framed.write (by decide) (saved sp guard r m)

private theorem restore {mode : Option Permissions}
    (access : Need mode (fun a => Access a base sp guard (r 10))) (t : Nat → Word)
    (ctx : Input base sp guard r m p stop bytes)
    (stack : sp = r 2 + (-128)) (link : r 1 &&& ~~~1 = r 1)
    (done : Complete base sp guard r accurate (save sp guard p r m) (sigOpCount accurate bytes)
      ⟨base + 148, t, out⟩) :
    RunToRetC mode ⟨base + 148, t, out⟩ (Returned r m (sx (word (sigOpCount accurate bytes)))) := by
  obtain ⟨_, keep, writes, count⟩ := done
  dsimp only at keep writes count
  have frame := framed sp guard p r m
  have same := combined (by decide) frame writes
  have hm := same.mapped ctx.text ctx.counter
  have top : t 2 = sp := keep.1
  have addr : t 23 = guard := keep.2.2.2.2.2.2.2.1
  have canary : readLE out (sp + 24) 8 = readLE out guard 8 := by
    rw [same _ _ ctx.canary, savedWord writes (by decide) (by decide)]
    simp (disch := decide) only [save, spills, List.foldl_cons, List.foldl_nil, store64,
      DisjointRead.read_field, read_eight]
  have ex : Need mode (fun a => TextAccess a base coreRV64SigOps.size) :=
    fun a h => (access a h).text
  have read (off : Word) (hi : off.toNat + 8 ≤ 128) (aligned : off.toNat % 8 = 0) :
      Need mode (fun a => DataAccess a.readable (sp + off) 8) :=
    fun a h => Spend.rvSlot (access a h).read (access a h).aligned hi (by decide) aligned
  rv_block hm
  rw [top, addr]
  refine ⟨read _ (by decide) (by decide), fun a h => (access a h).key, ?_⟩
  rw [canary, BitVec.xor_self]
  erw [ite_eq_right (by decide : ((0 : Word) != 0) ≠ true)]
  rv_block hm
  rw [top]
  iterate 11 refine ⟨read _ (by decide) (by decide), ?_⟩
  simp (disch := decide) only [savedWord writes, save, spills, List.foldl_cons, List.foldl_nil,
    store64, DisjointRead.read_field, read_eight]
  have up : sp + 128 = r 2 := by
    rw [stack, BitVec.add_neg_eq_sub, BitVec.sub_add_cancel]
  have low : sp - word 112 = r 2 - 240 := by
    rw [stack]
    unfold word
    bv_decide
  rw [low] at same
  obtain ⟨_, _, _, _, _, _, _, _, _, gp, tp, s10, s11⟩ := keep
  exact ⟨link, ⟨rfl, up, gp, tp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, s10, s11⟩, count, same⟩

private theorem start {mode : Option Permissions}
    (access : Need mode (fun a => Access a base sp guard (r 10) ∧
      Span a.readable p bytes.length)) (t : Nat → Word)
    (ctx : Input base sp guard r m p stop bytes)
    (stack : sp = r 2 + (-128)) (link : r 1 &&& ~~~1 = r 1)
    (got : External sp 112 128 (slot base) 8) (addr : readLE m (slot base) 8 = guard)
    (even : (base + 104) &&& ~~~1 = base + 104)
    (top : t 2 = sp) (obj : t 25 = r 10) (flag : t 22 = if accurate then 1 else 0)
    (canary : t 23 = guard) (gp : t 3 = r 3) (tp : t 4 = r 4)
    (s10 : t 26 = r 26) (s11 : t 27 = r 27)
    (size : t 15 = sx (readLE m (r 10 + 28) 4)) (pos : t 13 = p) :
    RunToRetC mode ⟨base + 58, t, save sp guard p r m⟩
      (Returned r m (sx (word (sigOpCount accurate bytes)))) := by
  have frame := framed sp guard p r m
  obtain ⟨site, view, data⟩ := ctx.ready (by decide) frame
  have live : Live base sp guard r (save sp guard p r m) stop :=
    ⟨site, lower got (by decide), (frame _ _ (upper got)).trans addr, even⟩
  have cursor : readLE (save sp guard p r m) (sp + 16) 8 = p := read_eight ..
  have load : t 15 = sx (readLE (save sp guard p r m) (r 10 + 28) 4) := by
    erw [frame _ _ ((upper ctx.header).field 28 4 (by decide))]
    exact size
  have hm := site.counter
  have ex : Need mode (fun a => TextAccess a base coreRV64SigOps.size) :=
    fun a h => (access a h).1.text
  have launch : ∀ u, Held sp guard r accurate u →
      u 15 = sx (readLE (save sp guard p r m) (r 10 + 28) 4) → u 13 = p →
      u 18 = word invalidOpcode.toNat → u 9 = sx (word 0) →
      RunToRetC mode ⟨base + 78, u, save sp guard p r m⟩
        (Returned r m (sx (word (sigOpCount accurate bytes)))) := by
    intro u held tag atStart old count
    have firstTest : ArrivesWith mode ⟨base + 78, u, save sp guard p r m⟩
        (Tested base sp guard r accurate (save sp guard p r m) p stop invalidOpcode 0) := by
      cases mode with
      | none => exact first hm held site.last tag atStart old count
      | some a =>
        exact firstWithAccess ex (Need.some.mpr (access a rfl).1.pointer)
          hm held site.last tag atStart old count
    obtain ⟨s, prefixPath, test⟩ := firstTest
    have run : ArrivesWith mode s
        (Complete base sp guard r accurate (save sp guard p r m)
          (0 + sigOpCountFrom accurate invalidOpcode bytes)) := by
      cases mode with
      | none => exact loop bytes s live view data cursor test
      | some _ => exact loopWithAccess bytes s access live view data cursor test
    obtain ⟨⟨pc, regs, heap⟩, path, done⟩ := run
    have pcEq : pc = base + 148 := done.1
    subst pc
    rw [Nat.zero_add] at done
    have rest := restore (fun a h => (access a h).1) regs ctx stack link done
    have trace := prefixPath.trans path
    cases mode with
    | none =>
      obtain ⟨before, after, tail, ret⟩ := rest
      exact ⟨before, after, trace.trans tail, ret⟩
    | some _ => exact Returns.prepend trace rest
  rv_block hm 78
  rw [top]
  refine launch _ ?_ ?_ ?_ ?_ ?_
  · exact ⟨top, rfl, rfl, flag, rfl, rfl, rfl, canary, obj, gp, tp, s10, s11⟩
  · exact load
  · exact pos
  · rfl
  · rfl

private theorem choose {mode : Option Permissions}
    (access : Need mode (fun a => Access a base sp guard (r 10) ∧
      Span a.readable p bytes.length)) (t : Nat → Word)
    (ctx : Input base sp guard r m p stop bytes)
    (stack : sp = r 2 + (-128)) (link : r 1 &&& ~~~1 = r 1)
    (got : External sp 112 128 (slot base) 8) (addr : readLE m (slot base) 8 = guard)
    (even : (base + 104) &&& ~~~1 = base + 104)
    (top : t 2 = sp) (obj : t 25 = r 10) (flag : t 22 = if accurate then 1 else 0)
    (canary : t 23 = guard) (gp : t 3 = r 3) (tp : t 4 = r 4)
    (s10 : t 26 = r 26) (s11 : t 27 = r 27)
    (size : t 15 = sx (readLE m (r 10 + 28) 4)) (lim : t 14 = 28)
    (direct : t 13 = r 10) (ref : t 10 = r 10) :
    RunToRetC mode ⟨base + 50, t, spills sp guard r m⟩
      (Returned r m (sx (word (sigOpCount accurate bytes)))) := by
  have ex : Need mode (fun a => TextAccess a base coreRV64SigOps.size) :=
    fun a h => (access a h).1.text
  have write : Need mode (fun a => DataAccess a.writable (sp + 16) 8) :=
    fun a h => Spend.rvSlot (access a h).1.write (access a h).1.aligned
      (by decide) (by decide) (by decide)
  have frame := saved sp guard r m
  have hm := frame.mapped (upper ctx.text) ctx.counter
  have ptr : readLE (spills sp guard r m) (r 10) 8 = readLE m (r 10) 8 := by
    have sep := (upper ctx.header).field 0 8 (by decide)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using frame _ _ sep
  rv_block hm
  rw [lim, size]
  have bound := ctx.view.bound
  rcases ctx.storage with ⟨tag, small, inline⟩ | ⟨tag, data⟩
  · have le : (word bytes.length).toNat ≤ (28 : Word).toNat := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact small
    rw [tag, show sx (word bytes.length) = word bytes.length from extend_small bound,
      ite_eq_left (decide_eq_true le)]
    rv_block hm
    rw [top, direct.trans inline]
    refine ⟨write, ?_⟩
    exact start access t ctx stack link got addr even top obj flag canary gp tp s10 s11 size
      (direct.trans inline)
  · have large := (externalS bound).1
    rw [tag, ite_eq_right (fun h => (Nat.not_le.mpr large) (of_decide_eq_true h))]
    rv_block hm
    rw [top, ref, ptr, data]
    refine ⟨fun a h => (access a h).1.pointer, write, ?_⟩
    exact start access _ ctx stack link got addr even top obj flag canary gp tp s10 s11 size rfl

private theorem resume {mode : Option Permissions} {pc : Word} {t : Nat → Word}
    {post : State → Prop}
    (valid : Mapped base coreRV64SigOps m)
    (run : Mapped base coreRV64SigOps m → RunToRetC mode ⟨pc, t, m⟩ post) :
    RunToRetC mode ⟨pc, t, m⟩ post := run valid

local macro "saveBlock " safe:ident write:ident : tactic =>
  `(tactic|
    (refine ⟨$write _ (by decide) (by decide), ?_⟩
     apply resume
     · apply mapped_store $safe
       · decide
       · assumption
     intro current
     rv_block current 50))

private theorem execute {mode : Option Permissions}
    (access : Need mode (fun a => Access a base sp guard (r 10) ∧
      Span a.readable p bytes.length)) (ctx : Input base sp guard r m p stop bytes)
    (stack : sp = r 2 + (-128)) (link : r 1 &&& ~~~1 = r 1)
    (got : External sp 112 128 (slot base) 8) (addr : readLE m (slot base) 8 = guard)
    (even : (base + 104) &&& ~~~1 = base + 104)
    (flag : r 11 = if accurate then 1 else 0) :
    RunToRetC mode ⟨base, r, m⟩ (Returned r m (sx (word (sigOpCount accurate bytes)))) := by
  have ex : Need mode (fun a => TextAccess a base coreRV64SigOps.size) :=
    fun a h => (access a h).1.text
  have write (off : Word) (hi : off.toNat + 8 ≤ 128) (aligned : off.toNat % 8 = 0) :
      Need mode (fun a => DataAccess a.writable (sp + off) 8) :=
    fun a h => Spend.rvSlot (access a h).1.write (access a h).1.aligned hi (by decide) aligned
  have hm := ctx.counter
  have text := upper ctx.text
  let first := store64 m (sp + 56) (r 23)
  have field : readLE first (r 10 + 28) 4 = readLE m (r 10 + 28) 4 :=
    (((upper ctx.header).field 28 4 (by decide)).storeField 56 8 (by decide)).read_store m _
  have pointer : readLE first (base + 0x6b131a#64) 8 = guard := by
    have load : readLE first (slot base) 8 = guard :=
      (((upper got).storeField 56 8 (by decide)).read_store m _).trans addr
    rw [slot, target, BitVec.add_assoc] at load
    exact load
  have copy : readLE first guard 8 = readLE m guard 8 :=
    ((upper ctx.canary).storeField 56 8 (by decide)).read_store m _
  dsimp only [first] at pointer copy field
  conv => arg 2; arg 1; rw [← BitVec.add_zero base]
  rv_block hm
  rw [← BitVec.add_assoc (r 2), ← stack]
  saveBlock text write
  simp only [BitVec.reduceAdd, field, pointer, copy]
  refine ⟨fun a h => (access a h).1.tag, ?_, fun a h => (access a h).1.key, ?_⟩
  · intro a h
    have load := (access a h).1.cell
    rw [slot, target, BitVec.add_assoc] at load
    exact load
  iterate 11 saveBlock text write
  refine choose access _ ctx stack link got addr even ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first | rfl | exact flag

/-- The relocated RV64 counter retires the compressed return with the
low word of the Lean count sign-extended according to the ABI. -/
theorem returns_word (bias : Word) (r : Nat → Word) (m : Memory) (p stop guard : Word)
    (bytes : List UInt8) (accurate : Bool)
    (ctx : Input (bias + coreRV64SigOpsBase) (r 2 + (-128)) guard r m p stop bytes)
    (got : External (r 2 + (-128)) 112 128 (slot (bias + coreRV64SigOpsBase)) 8)
    (addr : readLE m (slot (bias + coreRV64SigOpsBase)) 8 = guard)
    (even : (bias + coreRV64SigOpsBase + 104) &&& ~~~1 = bias + coreRV64SigOpsBase + 104)
    (link : r 1 &&& ~~~1 = r 1) (flag : r 11 = if accurate then 1 else 0) :
    FinishesC ⟨bias + coreRV64SigOpsBase, r, m⟩
      (Returned r m (sx (word (sigOpCount accurate bytes)))) :=
  execute (mode := none) (by simp [Need]) ctx rfl link got addr even flag

/-- Whenever the maximum possible count fits in a signed 32-bit word,
the pinned counter returns the exact Lean count with the caller restored. -/
theorem returns_getSigOpCount (bias : Word) (r : Nat → Word) (m : Memory) (p stop guard : Word)
    (bytes : List UInt8) (accurate : Bool)
    (ctx : Input (bias + coreRV64SigOpsBase) (r 2 + (-128)) guard r m p stop bytes)
    (got : External (r 2 + (-128)) 112 128 (slot (bias + coreRV64SigOpsBase)) 8)
    (addr : readLE m (slot (bias + coreRV64SigOpsBase)) 8 = guard)
    (even : (bias + coreRV64SigOpsBase + 104) &&& ~~~1 = bias + coreRV64SigOpsBase + 104)
    (link : r 1 &&& ~~~1 = r 1) (flag : r 11 = if accurate then 1 else 0)
    (fits : 20 * bytes.length < 2 ^ 31) :
    FinishesC ⟨bias + coreRV64SigOpsBase, r, m⟩
      (Returned r m (word (sigOpCount accurate bytes))) := by
  have run := returns_word bias r m p stop guard bytes accurate ctx got addr even link flag
  rw [(exactCount accurate bytes fits).1] at run
  exact run

/-- The counter checks all accesses, including every call to the linked
reader, and returns the sign-extended low word of the Lean count. -/
theorem checked_word {perm : Permissions} (bias : Word) (r : Nat → Word)
    (m : Memory) (p stop guard : Word)
    (bytes : List UInt8) (accurate : Bool)
    (ctx : Input (bias + coreRV64SigOpsBase) (r 2 + (-128)) guard r m p stop bytes)
    (got : External (r 2 + (-128)) 112 128 (slot (bias + coreRV64SigOpsBase)) 8)
    (addr : readLE m (slot (bias + coreRV64SigOpsBase)) 8 = guard)
    (even : (bias + coreRV64SigOpsBase + 104) &&& ~~~1 = bias + coreRV64SigOpsBase + 104)
    (link : r 1 &&& ~~~1 = r 1) (flag : r 11 = if accurate then 1 else 0)
    (access : Access perm (bias + coreRV64SigOpsBase) (r 2 + (-128)) guard (r 10))
    (read : Span perm.readable p bytes.length) :
    Returns perm ⟨bias + coreRV64SigOpsBase, r, m⟩
      (Returned r m (sx (word (sigOpCount accurate bytes)))) :=
  execute (mode := some perm) (Need.some.mpr ⟨access, read⟩) ctx rfl link got addr even flag

/-- When the worst-case count fits, the checked counter restores the
caller and returns the exact Lean count for either accuracy flag. -/
theorem checked_getSigOpCount {perm : Permissions} (bias : Word) (r : Nat → Word)
    (m : Memory) (p stop guard : Word)
    (bytes : List UInt8) (accurate : Bool)
    (ctx : Input (bias + coreRV64SigOpsBase) (r 2 + (-128)) guard r m p stop bytes)
    (got : External (r 2 + (-128)) 112 128 (slot (bias + coreRV64SigOpsBase)) 8)
    (addr : readLE m (slot (bias + coreRV64SigOpsBase)) 8 = guard)
    (even : (bias + coreRV64SigOpsBase + 104) &&& ~~~1 = bias + coreRV64SigOpsBase + 104)
    (link : r 1 &&& ~~~1 = r 1) (flag : r 11 = if accurate then 1 else 0)
    (fits : 20 * bytes.length < 2 ^ 31)
    (access : Access perm (bias + coreRV64SigOpsBase) (r 2 + (-128)) guard (r 10))
    (read : Span perm.readable p bytes.length) :
    Returns perm ⟨bias + coreRV64SigOpsBase, r, m⟩
      (Returned r m (word (sigOpCount accurate bytes))) := by
  have run := checked_word bias r m p stop guard bytes accurate ctx got addr even link flag
    access read
  rw [(exactCount accurate bytes fits).1] at run
  exact run

end BtcLean.Impl.ISA.RV64.SigOps
