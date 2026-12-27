import BtcLean.Impl.ISA.RV64.CoreCheckerJoin
import BtcLean.Impl.ISA.RV64.CoreEvalMultiPhase
import BtcLean.Impl.ISA.RV64.CoreEvalMultiWalkCode
import BtcLean.Impl.ISA.RV64.CoreHelperLinked
import BtcLean.Impl.ISA.Spend.MultisigStep

/-!
  # The match of signatures and keys on RV64

  Checked claims:
  * One round checks the encoding of a signature and of a key and asks the
    signature checker.
  * `walkLoop`: the loop has the result of the reference walk, including the
    error for a signature that is not strict DER.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Spend (resume)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion CheckContext Context)
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Secp256k1 (Point)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first m heap : Memory} {cell data old out table tx cache key : Word} {E : EvalCall}
  {mine more os : List (Word × Nat)} {k j n n' i a b left keys cap room outCap total : Nat}
  {code last : List UInt8} {rows : List StackRow} {u : State} {post : State → Prop}
  {ctx : CheckContext} {c : Context} {spill : List (Word × Nat × Word)}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The stack below the frame. -/
def lowRange (E : EvalCall) : Word × Nat := (E.sp + 18446744073709485840#64, 65776)

/-- A call that changes only the stack below the frame keeps every slot. -/
theorem Middle.called (h : Middle H S first E spill k data cap code more m)
    (fixed : EvalFixed p H lib S base start cell E) (keep : H.Keeps [lowRange E] m heap)
    (far : ∀ z ∈ slotsOf spill, SlotsApart (18446744073709485840#64, 65776) z)
    (work : HeapWork H S first heap (scriptBlocks data cap ++ more) j) :
    Middle H S first E spill j data cap code more heap :=
  h.step fixed keep (List.forall_mem_singleton.mpr
    (.inl ⟨lowRange E, List.mem_cons_of_mem _ List.mem_cons_self, .refl⟩))
    (List.forall_mem_singleton.mpr (SlotsApart.spots (r := (18446744073709485840#64, 65776))
      (s := (896#64, 32)) (by decide)))
    (List.forall_mem_singleton.mpr fun z mem => (far z mem).spots) work

/-- Stores below the frame are such a call. -/
theorem Middle.below (h : Middle H S first E spill k data cap code more m)
    (fixed : EvalFixed p H lib S base start cell E) (keep : Changes (spots E.sp os) m heap)
    (low : ∀ o ∈ os, (o.1 - 18446744073709485840#64).toNat + o.2 ≤ 65776)
    (far : ∀ z ∈ slotsOf spill, SlotsApart (18446744073709485840#64, 65776) z) :
    Middle H S first E spill k data cap code more heap := by
  have wide : Changes (spots E.sp [(18446744073709485840#64, 65776)]) m heap :=
    StackBlock.spots_cover keep fun o mem => ⟨_, List.mem_singleton_self _, low o mem⟩
  exact h.called fixed (.changes wide (fixed.frame.owned (os := [(18446744073709485840#64, 65776)])
    h.work (by decide))) far (fixed.frame.changes h.work wide (by decide))

/-- The registers of the walk survive a call. -/
theorem walkCalled {g : Nat → Word} {pc : Word} {v : State} (h : Regs (walkLive E b) g)
    (site : CallSite E.sp g pc v) : Regs (walkLive E b) v.regs :=
  h.called [2, 3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 27] rfl (by decide) (walkLive_all h).1 site

/-- The slots that the walk reads: its spills, the distance of the next
signature from the top and the number of signatures left. -/
def walkHeld (E : EvalCall) (keys a left : Nat) : List (Word × Nat × Word) :=
  (136#64, 8, word a) :: (128#64, 8, word left) :: walkSpills E keys

/-- With them the pointer to the key of the round. -/
def roundHeld (E : EvalCall) (keys a left : Nat) (key : Word) : List (Word × Nat × Word) :=
  (120#64, 8, key) :: walkHeld E keys a left

/-- They are above the stack of the callees. -/
theorem roundHeld_far : ∀ z ∈ slotsOf (roundHeld E keys a left key),
    SlotsApart (18446744073709485840#64, 65776) z :=
  (by decide : ∀ z ∈ [((120#64 : Word), 8), (136#64, 8), (128#64, 8), (144#64, 8), (152#64, 8),
    (160#64, 4)], SlotsApart (18446744073709485840#64, 65776) z)

/-- They lie in the frame. -/
theorem roundHeld_fit : ∀ z ∈ slotsOf (roundHeld E keys a left key),
    (z.1 + 65776#64).toNat + z.2 ≤ 67520 :=
  (by decide : ∀ z ∈ [((120#64 : Word), 8), (136#64, 8), (128#64, 8), (144#64, 8), (152#64, 8),
    (160#64, 4)], (z.1 + 65776#64).toNat + z.2 ≤ 67520)

private theorem shift (sp z o : Word) : sp - z + o = sp + (o - z) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-z), ← BitVec.sub_eq_add_neg]

/-- What a refused signature leaves behind. -/
def Refused {p : Permissions} (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (first : Memory) (E : EvalCall) (k : Nat) (data : Word) (cap : Nat)
    (code : List UInt8) : Prop :=
  ∀ v b, v.pc = evalEntry + 11146 → Regs (walkLive E b) v.regs → readLE v.mem E.err 4 = word 23 →
    Middle H S first E [] k data cap code [] v.mem → Served p lib post v

/-- The encodings of the signature and of the key are checked. -/
private theorem walkRules
    (ph : Phase p H lib S base start cell E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H lib S base E table tx cache ctx c.flags c.sigVersion)
    (mid : Middle H S first E (walkHeld E keys a left) k data cap code [] u.mem)
    (pc : u.pc = evalEntry + 10738) (live : Regs (walkLive E b) u.regs)
    (r14 : u.regs 14 = out) (r15 : u.regs 15 = word (24 * rows.length))
    (pos : 0 < a) (le : a ≤ rows.length) (few : a < 64) (pos' : 0 < b) (le' : b ≤ rows.length)
    (pass : checkSignatureEncoding c.flags (rows[rows.length - a]'(by omega)).bytes = .ok () →
      ∀ v, v.pc = evalEntry + 10850 → Regs (walkLive E b) v.regs →
        v.regs 26 = out + word (24 * (rows.length - a)) → v.regs 10 = 1 →
        Middle H S first E (roundHeld E keys a left (out + word (24 * (rows.length - b)))) k data
          cap code [] v.mem → Served p lib post v)
    (refuse : checkSignatureEncoding c.flags (rows[rows.length - a]'(by omega)).bytes =
        .error .sigDer → Refused H lib post S first E k data cap code) :
    Served p lib post u := by
  have fixed := ph.fixed
  have ses := ph.ses
  have room' := ph.area
  have fits := le_trans ph.stage.stack.fits ph.stage.stack.small
  have lt : rows.length - a < rows.length := by omega
  have operand := ph.operand lt
  have small := ph.stage.short _ (List.getElem_mem lt)
  have split (z : Word) : E.sp - z + z = E.sp := BitVec.sub_add_cancel E.sp z
  have inner : StackFrame S 4096 96 (E.sp - 96#64) :=
    fixed.frame.callee (split 96#64).symm (by decide) (by decide) (by decide)
  have inner2 : StackFrame S 4096 32 (E.sp - 32#64) :=
    fixed.frame.callee (split 32#64).symm (by decide) (by decide) (by decide)
  have flagsAt := ph.constant mid.keeps (o := 56#64) (i := 8) (by decide)
    (by simp [EvalCall.cells] : (56#64, 8, E.flags) ∈ E.cells)
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, live1, r26, r8, pc1, link, a0, a1, a2, mem1⟩ := walkHead (ph.linked mid.work)
    room' live r14 r15 (mid.cells (136#64, 8, word a) (by simp [walkHeld])) flagsAt pos le few pos'
    le' (by omega)
  -- the pointer to the key
  have mid1 : Middle H S first E (roundHeld E keys a left (out + word (24 * (rows.length - b)))) k
      data cap code [] t.mem := by
    have stored := mid.stores (os := [(120#64, 8)]) fixed (heap := t.mem)
      (by simpa only [mem1, spots, List.map_cons, List.map_nil] using storeLE_changes)
      (by decide) (by decide) (by decide) (List.forall_mem_singleton.mpr fun z mem =>
        SlotsApart.spots (r := (120#64, 8)) (s := z)
          ((by decide : ∀ z ∈ [((136#64 : Word), 8), (128#64, 8), (144#64, 8), (152#64, 8),
            (160#64, 4)], SlotsApart (120#64, 8) z) z mem))
    refine stored.renew (List.forall_mem_cons.mpr ⟨?_, stored.cells⟩) roundHeld_fit
    rw [mem1]
    exact X86.StackReads.eight _ _ _
  clear mem1
  have call : Calling (E.sp - 96#64 + 96#64) t.regs t.mem sigRule (evalEntry + 10834) t :=
    ⟨pc1, rfl, link, (walkLive_all live1).1.trans (split 96#64).symm, fun _ _ => rfl⟩
  have clear : DisjointRead E.err 4 (E.sp - 96#64 - BitVec.ofNat 64 4096) 4192 := by
    rw [show E.sp - 96#64 - BitVec.ofNat 64 4096 = E.sp + 18446744073709547424#64 by bv_omega]
    exact (fixed.errApart.mono (E.slot 18446744073709547424#64 4192 (by decide))).symm.reads
  obtain ⟨v, path2, site, heap, keep, state⟩ := signatureRule ses inner mid1.work call (by decide)
    a0 (a1.trans spend.flagsArg) a2 operand.read operand.even
    (operand.away.mono inner.inside).reads (operand.begin mid1.work) (operand.finish mid1.work)
    small operand.readData (operand.awayData.mono inner.inside).reads (operand.contents mid1.work)
    fixed.errSome (err_write fixed) clear (fixed.ses.away.mono fixed.errInside).reads
    (fixed.ses.slotAway.mono fixed.errInside).reads
  rw [split] at site
  have keep' : Changes (spots E.sp [(18446744073709551496#64, 24), (18446744073709551544#64, 72)])
      t.mem heap := by
    simpa only [spots, List.map_cons, List.map_nil, shift, BitVec.reduceSub] using keep
  have mid2 := mid1.below fixed keep' (by decide) roundHeld_far
  have live2 := walkCalled live1 site
  have s26 := site.kept 26 (by decide)
  have s8 := site.kept 8 (by decide)
  have pc2 := site.pc
  rcases state with ⟨good, bit, mem⟩ | ⟨bad, bit, mem⟩
  · rw [← mem] at mid2
    obtain ⟨pc0, r2, m2⟩ := v
    dsimp only at *
    subst pc2
    obtain ⟨w, path3, live3, t26, pc3, link, b0, b1, b2, b3, mem3⟩ := walkKey
      (ph.linked mid2.work) room' live2 (s8.trans r8) bit
      (mid2.cells (120#64, 8, _) List.mem_cons_self)
      (mid2.cells (144#64, 8, _) (by simp [roundHeld, walkHeld, walkSpills]))
    rw [← mem3] at mid2
    have call2 : Calling (E.sp - 32#64 + 32#64) w.regs w.mem keyRule (evalEntry + 10850) w :=
      ⟨pc3, rfl, link, (walkLive_all live3).1.trans (split 32#64).symm, fun _ _ => rfl⟩
    obtain ⟨x, path4, site2, bit2, keep2⟩ := publicKeyRule (ses.code mid2.work) (inner2.room ses)
      (inner2.seen ses mid2.work) call2 (by decide) (b1.trans spend.flagsArg)
    rw [split] at site2
    have keep2' : Changes (spots E.sp [(18446744073709551592#64, 8), (18446744073709551608#64, 8)])
        w.mem x.mem := by
      simpa only [spots, List.map_cons, List.map_nil, shift, BitVec.reduceSub] using keep2
    exact .code path (.code path2 (.code path3 (.code path4 (pass good x site2.pc
      (walkCalled live3 site2) (((site2.kept 26 (by decide)).trans t26).trans (s26.trans r26)) bit2
      (mid2.below fixed keep2' (by decide) roundHeld_far)))))
  · have status : readLE v.mem E.err 4 = word 23 := by
      rw [mem, X86.StackReads.four]
      decide
    have keepErr : Changes [(E.err, 4)] heap v.mem := mem ▸ storeLE_changes
    have inside : ∀ r ∈ [(E.err, 4)], ∃ q ∈ S :: (scriptBlocks data cap ++ []), ISA.Part r q :=
      List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, fixed.errInside⟩
    have mid3 : Middle H S first E [] k data cap code [] v.mem :=
      mid2.forget.step fixed (.changes keepErr fun r mem => mid2.work.owned (inside r mem))
        (List.forall_mem_singleton.mpr (.inl ⟨_, List.mem_cons_self, .refl⟩))
        (List.forall_mem_singleton.mpr (fixed.errApart.mono (E.slot 896#64 32 (by decide))).symm)
        (fun _ _ => List.forall_mem_nil _) (mid2.work.changes keepErr inside)
    obtain ⟨pc0, r2, m2⟩ := v
    dsimp only at *
    subst pc2
    obtain ⟨w, path3, pc, mem2, regs⟩ := walkRefuse (ph.linked mid3.work) bit (.inl rfl)
    exact .code path (.code path2 (.code path3 (refuse bad w b pc
      (live2.keep _ rfl fun j mem => regs j ((by decide : ∀ j ∈ [2, 3, 4, 9, 18, 19, 20, 21, 22, 23,
        24, 25, 27], j ≠ 8) j mem)) (by rw [mem2]; exact status) (mem2 ▸ mid3))))

/-- The checker gets the signature, the key and the copied script code. -/
private theorem walkCheck (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (ph : Phase p H lib S base start cell E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H lib S base E table tx cache ctx c.flags c.sigVersion)
    (mid : Middle H S first E (roundHeld E keys a left (out + word (24 * i))) (k + 1) data cap code
      [] u.mem)
    (short : code.length < 2 ^ 30) (pc : u.pc = evalEntry + 10850)
    (live : Regs (walkLive E b) u.regs) (sigAt : u.regs 26 = out + word (24 * n'))
    (pass : u.regs 10 = 1) (lt : n' < rows.length) (lt' : i < rows.length)
    (next : ∀ v, v.pc = evalEntry + 10872 → Regs (walkLive E b) v.regs → v.regs 8 = 1 →
      v.regs 10 = (if ctx.checkEcdsa rows[n'].bytes rows[i].bytes code c.sigVersion then 1 else 0) →
      Middle H S first E (roundHeld E keys a left (out + word (24 * i))) k data cap code [] v.mem →
      Served p lib post v) : Served p lib post u := by
  have fixed := ph.fixed
  have ses := ph.ses
  have room' := ph.area
  have spending : Spending p H lib S first E.checker table tx cache ctx c.sigVersion :=
    spend.spend.later fixed.ses.write ph.stage.work .refl
  have object := spending.object
  have operand := ph.operand lt
  have operand' := ph.operand lt'
  have small := ph.stage.short _ (List.getElem_mem lt)
  have checkerSlot := ph.constant mid.keeps (o := 88#64) (i := 8) (by decide)
    (by simp [EvalCall.cells] : (88#64, 8, E.checker) ∈ E.cells)
  have method : readLE u.mem E.checker 8 = table := by
    simpa using (object.field mid.work 0 8 (by decide)).trans (by simpa using object.method)
  have entry : readLE u.mem table 8 = checkRule :=
    (mid.work.read (fun x lt => ph.stage.work.old (spend.entryOwn x lt))
      spend.entryAway.reads).trans
      ((ph.stage.work.read spend.entryOwn spend.entryAway.reads).trans spend.entry)
  have split : E.sp - 224#64 + 224#64 = E.sp := BitVec.sub_add_cancel E.sp _
  have outer : StackFrame S 65536 0 (E.sp - 224#64 + 224#64) :=
    fixed.frame.callee (split.symm.trans (BitVec.add_zero _).symm) (by decide) (by decide)
      (by decide)
  have frame1 : StackFrame S 61440 224 (E.sp - 224#64) :=
    fixed.frame.callee split.symm (by decide) (by decide) (by decide)
  have inside : ISA.Part (E.sp + 896#64, 32) S := fixed.frame.slot 896#64 32 (by decide)
  have above : Apart (checkRange (E.sp - 224#64)) (E.sp + 896#64, 32) := by
    rw [show checkRange (E.sp - 224#64) = (E.sp + 18446744073709489952#64, 61664) from
      Prod.ext (by change E.sp - 224#64 - 61440#64 = _; bv_omega) rfl]
    exact SlotsApart.spots (r := (18446744073709489952#64, 61664)) (s := (896#64, 32)) (by decide)
  have align : (E.sp + 896#64).toNat % 8 = 0 := room'.even 896 8 (by decide)
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, live1, -, eight, pc1, link, a0, a1, a2, a3, a4, mem⟩ := walkAsk
    (ph.linked mid.work) room' live pass checkerSlot method entry
    (by simpa using first_access object.read object.even 8 (by decide) (by decide)) spend.entryRead
    (by decide) (mid.cells (120#64, 8, _) List.mem_cons_self)
    (mid.cells (152#64, 8, _) (by simp [roundHeld, walkHeld, walkSpills]))
  rw [← mem] at mid
  have work1 := mid.work
  rw [List.append_nil] at work1
  have call : Calling (E.sp - 224#64 + 224#64) t.regs t.mem checkRule (evalEntry + 10872) t :=
    ⟨pc1, rfl, link, (walkLive_all live1).1.trans split.symm, fun _ _ => rfl⟩
  refine .code path (checkerCall (post := post) (k := k) (need := 0) (ctx := ctx) ses spending.secp
    secp faithful outer (by decide) inside above operand small operand' object spending.kind
    spend.ecdsa
    (fun body last digest data cap _ _ hash =>
      digestCall sha ses frame1 inside above align short spending hash)
    t t.mem data cap t.regs call a0 (a1.trans sigAt) a2 a3 (a4.trans spend.versionArg) work1
    mid.script fun v site bit keep work => ?_)
  rw [split] at site keep
  have keep' : H.Keeps [lowRange E] t.mem v.mem := keep.parts
    (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, by
      rw [show E.sp - 65536#64 = E.sp + 18446744073709486080#64 by bv_omega]
      exact .offsets (by decide)⟩)
  exact next v site.pc (walkCalled live1 site) ((site.kept 8 (by decide)).trans eight) bit
    (mid.called fixed keep' roundHeld_far (by rw [List.append_nil]; exact work))

/-- What the walk leaves behind. -/
structure Walked (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (first : Memory) (E : EvalCall) (k : Nat) (data : Word) (cap : Nat)
    (code : List UInt8) (out : Word) (count total : Nat)
    (answer : Except Script.ScriptError Bool) : Prop where
  /-- An answer is in S0, and S9 has the number of elements to remove but
  one. -/
  good : ∀ ok, answer = .ok ok → ∀ v, v.pc = evalEntry + 11998 →
    Regs (cleanLive E (total - 1) ok out (out + word (24 * count))) v.regs →
    Middle H S first E [] k data cap code [] v.mem → Served p lib post v
  /-- The only error is a bad DER signature. -/
  bad : answer = .error .sigDer → Refused H lib post S first E k data cap code

/-- The loop has the result of the reference walk. -/
theorem walkLoop (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (checker : c.checker = ctx.spendChecker.signatureChecker none none)
    (ph : Phase p H lib S base start cell E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H lib S base E table tx cache ctx c.flags c.sigVersion)
    (short : code.length < 2 ^ 30) (totalAt : readLE first (E.sp + 184#64) 4 = word total)
    (small : total < 64) (some : 0 < total) (few : keys ≤ 20) :
    ∀ (ks sigs : List (List UInt8)) {a b : Nat} {u : State}, sigs ≠ [] →
    sigs.length ≤ ks.length →
    Middle H S first E (walkHeld E keys a sigs.length) (k + ks.length) data cap code [] u.mem →
    u.pc = evalEntry + 10738 → Regs (walkLive E b) u.regs → u.regs 14 = out →
    u.regs 15 = word (24 * rows.length) → ∀ _pos : 0 < a, ∀ _pos' : 1 < b,
    keys + 2 = b + ks.length → a + sigs.length ≤ 63 →
    (∀ i (lt : i < sigs.length), ∃ lt' : a + i ≤ rows.length,
      sigs[i] = (rows[rows.length - (a + i)]'(by omega)).bytes) →
    (∀ i (lt : i < ks.length), ∃ lt' : b + i ≤ rows.length,
      ks[i] = (rows[rows.length - (b + i)]'(by omega)).bytes) →
    Walked p H lib post S first E k data cap code out rows.length total (resume c code sigs ks) →
    Served p lib post u := by
  intro ks
  induction ks with
  | nil =>
    intro sigs a b u some enough
    exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp enough)) some
  | cons key ks ih =>
    intro sigs a b u some' enough mid pc live r14 r15 pos pos' sum wide sigEach keyEach done
    obtain ⟨sig, sigs, rfl⟩ := List.exists_cons_of_ne_nil some'
    simp only [List.length_cons] at *
    have fixed := ph.fixed
    have fits := le_trans ph.stage.stack.fits ph.stage.stack.small
    obtain ⟨le, sigIs⟩ := sigEach 0 (by omega)
    obtain ⟨le', keyIs⟩ := keyEach 0 (by omega)
    simp only [List.getElem_cons_zero, Nat.add_zero] at sigIs keyIs le le'
    rw [Spend.resume_cons (by omega), sigIs, keyIs, checker] at done
    refine walkRules ph spend mid pc live r14 r15 pos le (by omega) (by omega) le'
      (fun good v pc live sigAt bit mid => ?_) fun bad v b pc live status mid => ?_
    · rw [good] at done
      rw [show k + (ks.length + 1) = k + ks.length + 1 by omega] at mid
      refine walkCheck (c := c) sha secp faithful ph spend mid short pc live sigAt bit (by omega)
        (by omega) fun v pc live eight bit mid => ?_
      obtain ⟨head, end_⟩ := ph.header mid.keeps
      have total2 := (ph.slot mid.keeps (o := 184#64) (i := 4) (by decide)).trans totalAt
      obtain ⟨pc0, r, m0⟩ := v
      dsimp only at *
      subst pc
      change Walked p H lib post S first E k data cap code out rows.length total
        (if ctx.checkEcdsa _ _ code c.sigVersion then resume c code sigs ks
          else resume c code (_ :: sigs) ks) at done
      generalize ctx.checkEcdsa _ _ code c.sigVersion = ok at bit done
      obtain ⟨t, path, keep, index, left_, state⟩ := walkNext (ph.linked mid.work) ph.area live
        eight bit (mid.cells (136#64, 8, word a) (by simp [roundHeld, walkHeld]))
        (mid.cells (128#64, 8, word (sigs.length + 1)) (by simp [roundHeld, walkHeld]))
        (mid.cells (160#64, 4, word (keys + 1))
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) total2 small some
        ph.readVec fixed.vecEven head end_ fixed.apart.reads few (by omega) (by omega) (by omega)
        (by omega)
      have kept : Middle H S first E (walkSpills E keys) (k + ks.length) data cap code [] m0 :=
        mid.renew (fun v mem => mid.cells v (by simp [roundHeld, walkHeld, mem]))
          fun z mem => roundHeld_fit (E := E) (keys := keys) (a := a) (left := 0) (key := 0) z
            (.tail _ (.tail _ (.tail _ mem)))
      have moved := kept.stores fixed keep (by decide) (by decide) (by decide) fun o mem z mem' =>
        SlotsApart.spots ((by decide : ∀ o ∈ walkSlots, ∀ z ∈ [((144#64 : Word), 8), (152#64, 8),
          (160#64, 4)], SlotsApart o z) o mem z mem')
      have rest : keys + 1 - b = ks.length := by omega
      have width : out + word (24 * rows.length) + -out = word (24 * rows.length) := by
        rw [BitVec.add_comm out, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self,
          BitVec.add_zero]
      rw [rest, width] at state
      have goal : ∀ rem : List (List UInt8), rem.length = sigs.length + 1 - ok.toNat →
          Walked p H lib post S first E k data cap code out rows.length total
            (resume c code rem ks) →
          (∀ i (lt : i < rem.length), ∃ lt' : a + ok.toNat + i ≤ rows.length,
            rem[i] = (rows[rows.length - (a + ok.toNat + i)]'(by omega)).bytes) →
          Served p lib post t := by
        intro rem size done each
        rw [← size] at state left_
        by_cases stop : rem.length = 0 ∨ ks.length < rem.length
        · rw [ite_eq_left stop] at state
          refine done.good (decide (rem.length = 0)) ?_ t state.1 state.2 moved.fewer.forget
          rcases stop with none | short
          · rw [List.length_eq_zero_iff.mp none, Spend.resume_nil]
            simp
          · rw [Spend.resume_short short, decide_eq_false (by omega)]
        · rw [ite_eq_right stop] at state
          push Not at stop
          obtain ⟨pc, live, s14, s15⟩ := state
          refine ih rem (by rintro rfl; simp at stop) stop.2 (moved.renew
            (List.forall_mem_cons.mpr ⟨index, List.forall_mem_cons.mpr ⟨left_, moved.cells⟩⟩)
            fun z mem => roundHeld_fit (key := 0) z (List.mem_cons_of_mem _ mem)) pc live s14 s15
            (by omega) (by omega) (by omega) (by cases ok <;> simp at size ⊢ <;> omega) each
            (fun i lt => ?_) done
          obtain ⟨le, eq⟩ := keyEach (i + 1) (by omega)
          refine ⟨by omega, ?_⟩
          simp only [List.getElem_cons_succ] at eq
          rw [eq]
          simp only [show b + (i + 1) = b + 1 + i by omega]
      refine .code path ?_
      cases ok
      · refine goal (_ :: sigs) (by simp) (by simpa using done) fun i lt => ?_
        obtain ⟨le, eq⟩ := sigEach i (by simpa using lt)
        rw [← sigIs]
        exact ⟨by simpa using le, by simpa using eq⟩
      · refine goal sigs (by simp) (by simpa using done) fun i lt => ?_
        obtain ⟨le, eq⟩ := sigEach (i + 1) (by omega)
        simp only [List.getElem_cons_succ] at eq
        simp only [Bool.toNat_true]
        refine ⟨by omega, ?_⟩
        rw [eq]
        simp only [show a + (i + 1) = a + 1 + i by omega]
    · rw [bad] at done
      exact done.bad rfl v b pc live status mid.fewer

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
