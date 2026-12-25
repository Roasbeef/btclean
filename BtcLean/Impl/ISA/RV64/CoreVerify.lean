import BtcLean.Impl.ISA.RV64.CoreLaxParse
import BtcLean.Impl.ISA.RV64.CoreVerifyFrame

/-!
  # RV64 CPubKey::Verify at any stack address

  The function keeps the parsed key and the parsed pair on its own stack.

  Checked claims:
  * The returned bit is the reference ECDSA check with lax DER parsing.
  * Only the stack below the caller changes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open Core.SecpParse
open StackBlock (spots)
open X86 (Slots Slots.changes)
open X86.CheckSig (KeyTag)

/-- The frame of the function with the stack below it. -/
def verifyRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 50176, 50176 + 192)

/-- The same range without the saved registers. -/
def verifyLow (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 50176, 50176 + 136)

/-- The fixed facts of one call. The key is at `K`, the digest at `D` and
the vector with the signature at `V`. -/
structure VerifyJob (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (cell sp back K D V data : Word) (encode : Point → Vector UInt8 64)
    (sig : Nat → Nat → Vector UInt8 64) (key digest body : List UInt8) : Prop where
  /-- The program. -/
  ses : Session p H lib S base cell
  /-- The context of libsecp256k1. -/
  held : SecpHeld p H S base
  /-- The contract of libsecp256k1. -/
  cover : lib.Covers (secpLibrary p encode sig)
  /-- The object layouts determine their values. -/
  faithful : Faithful encode sig
  /-- The frame. -/
  frame : StackFrame S 50176 192 sp
  /-- The return address. -/
  even : back.toNat % 2 = 0
  /-- The first byte of the key fits its length. -/
  shape : Spend.HasKeyShape key
  /-- The key lies on the stack. -/
  keyStack : Part (K, key.length) S
  /-- It does not lie in the frame. -/
  keyAway : Apart (verifyRange sp) (K, key.length)
  /-- The bytes of the key. -/
  keyBytes : ShaReply.argument start K (word key.length) = key
  /-- The digest lies on the stack. -/
  digStack : Part (D, 32) S
  /-- It does not lie in the frame. -/
  digAway : Apart (verifyRange sp) (D, 32)
  /-- The bytes of the digest. -/
  dig : ShaReply.argument start D 32 = digest
  /-- The vector lies on the stack. -/
  vecStack : Part (V, 16) S
  /-- It is aligned for loads. -/
  vecEven : V.toNat % 8 = 0
  /-- It does not lie in the frame. -/
  vecAway : Apart (verifyRange sp) (V, 16)
  /-- The start of the signature. -/
  first : readLE start V 8 = data
  /-- The end of the signature. -/
  last : readLE start (V + 8#64) 8 = data + word body.length
  /-- The signature is short. -/
  bound : body.length < 2 ^ 31
  /-- The signature can be read. -/
  read : Span p.readable data body.length
  /-- It does not lie on the stack. -/
  away : Apart S (data, body.length)
  /-- The bytes of the signature. -/
  bytes : ShaReply.argument start data (word body.length) = body

/-- What the memory satisfies while the function runs. -/
structure VerifyMemory (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (mine : List (Word × Nat)) (k : Nat) (start : Memory) (sp guard back : Word)
    (g : Nat → Word) (m : Memory) : Prop where
  /-- The storage. -/
  work : HeapWork H S base m mine k
  /-- The saved registers. -/
  saved : Slots m sp (verifySaved g guard back)
  /-- The bound on the changes. -/
  trail : Changes [verifyRange sp] start m

/-- How the caller goes on. -/
def VerifyNext (p : Permissions) (lib : Library) (sp back : Word) (g : Nat → Word) (ok : Bool)
    (start : Memory) (post : State → Prop) : Prop :=
  ∀ v, CallSite (sp + 192#64) g back v → v.regs 10 = (if ok then 1 else 0) →
    Changes [verifyRange sp] start v.mem → Served p lib post v

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {mine rs : List (Word × Nat)} {k : Nat}
  {cell sp back site guard K D V data : Word} {g q : Nat → Word} {u : State}
  {post : State → Prop} {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {key digest body : List UInt8} {ok : Bool}

/-- A slot of the frame. -/
theorem verifyRange_slot (o : Word) (n : Nat) (fit : (o + 50176#64).toNat + n ≤ 50176 + 192) :
    Part (sp + o, n) (verifyRange sp) := frame_part (depth := 50176) (size := 192) o n fit

/-- A slot below the saved registers. -/
theorem verifyLow_slot (o : Word) (n : Nat) (fit : (o + 50176#64).toNat + n ≤ 50176 + 136) :
    Part (sp + o, n) (verifyLow sp) := frame_part (depth := 50176) (size := 136) o n fit

/-- Changes below the saved registers. -/
theorem VerifyMemory.step (h : VerifyMemory H S base mine k start sp guard back g m)
    (frame : StackFrame S 50176 192 sp) (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, Part r (verifyLow sp)) :
    VerifyMemory H S base mine k start sp guard back g heap := by
  have low : Part (verifyLow sp) (verifyRange sp) := .head (by decide)
  have apart : Apart (verifyLow sp) (sp + 136#64, 56) := by
    have := Apart.behind (a := sp - 50176#64) (n := 56) (k := 50176 + 136) 50312#64 (by decide)
      (by decide)
    rw [show sp - 50176#64 + 50312#64 = sp + 136#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)] at this
    exact this.symm
  exact ⟨h.work.changes keep fun r mem => ⟨S, List.mem_cons_self,
      ((inside r mem).trans low).trans frame.inside⟩,
    h.saved.changes keep (lo := 136) (n := 56)
      (Clear.apart (r := (sp + 136#64, 56)) fun r mem => apart.mono (inside r mem))
      (by simp [verifySaved]),
    h.trail.trans (keep.parts fun r mem => ⟨_, List.mem_cons_self, (inside r mem).trans low⟩)⟩

/-- The return with the bit in place. -/
private theorem VerifyJob.done
    (job : VerifyJob p H lib S base start cell sp back K D V data encode sig key digest body)
    (h : VerifyMemory H S base mine k start sp (readLE base cell 8) back g u.mem)
    (pc : u.pc = verifyRule + 70) (top : u.regs 2 = sp) (nine : u.regs 9 = cell)
    (kept : ∀ j ∈ [3, 4, 21, 22, 23, 24, 25, 26, 27], u.regs j = g j)
    (bit : u.regs 10 = if ok then 1 else 0) (next : VerifyNext p lib sp back g ok start post) :
    Served p lib post u := by
  obtain ⟨pc0, r0, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨v, path, site, mem, same⟩ := verifyLeave (job.ses.code h.work)
    (job.frame.room job.ses) top ((job.held.session job.ses h.work).frame job.frame) nine
    h.saved job.even kept
  exact .code path (next v site (same.trans bit) (mem ▸ h.trail))

/-- The registers between two calls. The signature object is at `x`. -/
private def VerifyHold (g : Nat → Word) (sp x digest cell : Word) (q : Nat → Word) : Prop :=
  ∀ j ∈ CoreSha.saved, q j = verifyHeld g sp x digest cell j

/-- The function's own registers do not matter for the caller. -/
private theorem VerifyHold.outer {x : Word} (h : VerifyHold g sp x D cell q) :
    ∀ j ∈ [3, 4, 21, 22, 23, 24, 25, 26, 27], q j = g j := fun j mem => by
  refine (h j (by
    simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢; omega)).trans ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The objects of the frame are apart from the stack of a call. -/
private theorem keyClear : Apart (sp + 18446744073709502464#64, 49152) (sp + 8#64, 64) :=
  SlotsApart.spots (r := (18446744073709502464#64, 49152)) (s := (8#64, 64)) (by decide)

private theorem sigClear : Apart (sp + 18446744073709502464#64, 49152) (sp + 72#64, 64) :=
  SlotsApart.spots (r := (18446744073709502464#64, 49152)) (s := (72#64, 64)) (by decide)

/-- The pair lies above the key. -/
private theorem objectsApart : Apart (sp + 72#64, 64) (sp + 8#64, 64) :=
  SlotsApart.spots (r := (72#64, 64)) (s := (8#64, 64)) (by decide)

private theorem callPart : Part (sp + 18446744073709502464#64, 49152) (verifyRange sp) :=
  verifyRange_slot _ _ (by decide)

/-- The last call decides the result. -/
private theorem VerifyJob.final
    (job : VerifyJob p H lib S base start cell sp back K D V data encode sig key digest body)
    (h : VerifyMemory H S base mine k start sp (readLE base cell 8) back g u.mem)
    (call : CallSite sp q (verifyRule + 154) u) (hold : VerifyHold g sp (sp + 72#64) D cell q)
    {point : Point} {r s : Nat} (parsed : parseSec1 key = some point)
    (pair : Der.parseLax body = some (r, s))
    (keyObj : ShaReply.argument u.mem (sp + 8#64) 64 = (encode point).toList)
    (sigObj : ShaReply.argument u.mem (sp + 72#64) 64 = (sig r (Ecdsa.normalizeS s)).toList)
    (next : VerifyNext p lib sp back g (Ecdsa.verifyEncoded false key body digest) start post) :
    Served p lib post u := by
  obtain ⟨pc0, r0, m0⟩ := u
  obtain ⟨pc, top, keep⟩ := call
  dsimp only at *
  subst pc
  have hold : VerifyHold g sp (sp + 72#64) D cell r0 := fun j mem =>
    (keep j mem).trans (hold j mem)
  have ks := job.held.session job.ses h.work
  have dig : ShaReply.argument m0 D 32 = digest :=
    (h.trail.argument (.single job.digAway.reads)).trans job.dig
  obtain ⟨u1, path1, call1, a0, a1, a2, a3⟩ := verifyPair ks.linked top
    (hold 8 (by simp [CoreSha.saved])) (hold 20 (by simp [CoreSha.saved]))
    (hold 19 (by simp [CoreSha.saved])) ks.secp
  rw [show r0 18 = D from hold 18 (by simp [CoreSha.saved])] at a2
  have small := Der.parseLax_lt pair
  have low := Ecdsa.normalizeS_le small.2.le
  refine .code path1 (call1.secp (k := .verify) job.cover (call1.mem ▸ ks.secp)
    (job.frame.room job.ses) (by decide) (by decide) a0 ?_ fun v site effect => ?_)
  · simp only [SecpService.needs, a1, a2, a3, call1.mem]
    exact ⟨(ks.stack (job.frame.slot _ _ (by decide))).1, call1.clearOfCall sigClear,
      (ks.stack job.digStack).1, call1.clearOfCall (job.digAway.mono callPart),
      (ks.stack (job.frame.slot _ _ (by decide))).1, call1.clearOfCall keyClear,
      key, point, r, Ecdsa.normalizeS s, parsed, small.1, low, keyObj, sigObj⟩
  · obtain ⟨change, point2, a, b, code, status, result⟩ := effect
    rw [call1.secpScratch, call1.mem] at change
    rw [a1, a2, a3, call1.mem, keyObj, sigObj, dig] at result
    have full := result
    obtain ⟨⟨key2, parsed2⟩, a_lt, b_low, points, pairs, -, -⟩ := result
    obtain rfl := job.faithful.2.1 _ _ (parseSec1_onCurve parsed) (parseSec1_onCurve parsed2)
      points
    obtain ⟨rfl, rfl⟩ := job.faithful.2.2 _ _ _ _ small.1 (low.trans_lt (by decide)) a_lt
      (b_low.trans_lt (by decide)) pairs
    rw [full.agrees parsed pair] at status
    have h2 := h.step job.frame change fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact verifyLow_slot _ _ (by decide)
    obtain ⟨pc2, r2, m2⟩ := v
    obtain ⟨pc3, top3, kept3⟩ := site
    dsimp only at *
    subst pc3
    obtain ⟨u3, path3, pc4, mem4, kept4, bit⟩ := verifyBit (r := r2)
      (ok := Ecdsa.verifyEncoded false key body digest) (job.ses.code h2.work)
      (status.trans (by split <;> rfl))
    have hold4 : VerifyHold g sp (sp + 72#64) D cell u3.regs := fun j mem =>
      (kept4 j (List.mem_cons_of_mem _ mem)).trans ((kept3 j mem).trans (hold j mem))
    exact .code path3 (job.done (mem4 ▸ h2) pc4 ((kept4 2 (by simp)).trans top3)
      (hold4 9 (by simp [CoreSha.saved])) hold4.outer bit next)

/-- The pair is normalized before the last call. -/
private theorem VerifyJob.middle
    (job : VerifyJob p H lib S base start cell sp back K D V data encode sig key digest body)
    (h : VerifyMemory H S base mine k start sp (readLE base cell 8) back g u.mem)
    (call : CallSite sp q (verifyRule + 140) u) (hold : VerifyHold g sp (sp + 72#64) D cell q)
    (good : u.regs 10 = 1)
    {point : Point} {r s : Nat} (parsed : parseSec1 key = some point)
    (pair : Der.parseLax body = some (r, s))
    (keyObj : ShaReply.argument u.mem (sp + 8#64) 64 = (encode point).toList)
    (sigObj : ShaReply.argument u.mem (sp + 72#64) 64 = (sig r s).toList)
    (next : VerifyNext p lib sp back g (Ecdsa.verifyEncoded false key body digest) start post) :
    Served p lib post u := by
  obtain ⟨pc0, r0, m0⟩ := u
  obtain ⟨pc, top, keep⟩ := call
  dsimp only at *
  subst pc
  have hold : VerifyHold g sp (sp + 72#64) D cell r0 := fun j mem =>
    (keep j mem).trans (hold j mem)
  have ks := job.held.session job.ses h.work
  obtain ⟨u1, path1, call1, a0, a1, a2⟩ := verifyNormalize ks.linked good top
    (hold 8 (by simp [CoreSha.saved])) (hold 19 (by simp [CoreSha.saved])) ks.secp
  have small := Der.parseLax_lt pair
  have use := ks.stack (job.frame.slot 72#64 64 (by decide))
  refine .code path1 (call1.secp (k := .normalize) job.cover (call1.mem ▸ ks.secp)
    (job.frame.room job.ses) (by decide) (by decide) a0 ?_ fun v site effect => ?_)
  · simp only [SecpService.needs, a1, a2, call1.mem]
    exact ⟨use.2, use.1, call1.clearOfCall sigClear, trivial, r, s, small.1, small.2, sigObj⟩
  · obtain ⟨change, code, status, a, b, result⟩ := effect
    rw [call1.secpScratch, a1, call1.mem] at change
    rw [a1, call1.mem, sigObj] at result
    obtain ⟨rfl, rfl⟩ := job.faithful.2.2 _ _ _ _ small.1 small.2 result.1 result.2.1
      result.2.2.1
    have h2 := h.step job.frame change fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact verifyLow_slot _ _ (by decide)
    refine job.final h2 site hold parsed pair ((change.argument (Clear.apart
      (r := (sp + 8#64, 64)) fun r mem => ?_)).trans keyObj) result.2.2.2.2 next
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact keyClear
    · exact objectsApart

/-- The signature is parsed after the key. -/
private theorem VerifyJob.second
    (job : VerifyJob p H lib S base start cell sp back K D V data encode sig key digest body)
    (h : VerifyMemory H S base mine k start sp (readLE base cell 8) back g u.mem)
    (call : CallSite sp q (verifyRule + 124) u) (hold : VerifyHold g sp V D cell q)
    (good : u.regs 10 = 1) {point : Point} (parsed : parseSec1 key = some point)
    (keyObj : ShaReply.argument u.mem (sp + 8#64) 64 = (encode point).toList)
    (next : VerifyNext p lib sp back g (Ecdsa.verifyEncoded false key body digest) start post) :
    Served p lib post u := by
  obtain ⟨pc0, r0, m0⟩ := u
  obtain ⟨pc, top, keep⟩ := call
  dsimp only at *
  subst pc
  have hold : VerifyHold g sp V D cell r0 := fun j mem => (keep j mem).trans (hold j mem)
  have ks := job.held.session job.ses h.work
  have at8 : r0 8 = V := hold 8 (by simp [CoreSha.saved])
  have stay {a : Word} {n : Nat} (away : Apart (verifyRange sp) (a, n)) :
      Clear [verifyRange sp] a n := .single away.reads
  have vec := (ks.stack job.vecStack).1
  obtain ⟨u1, path1, call1, a0, a1, a2⟩ := verifyKey (r := r0) (data := data)
    (len := word body.length) ks.linked good top
    (by rw [at8,
      h.trail.read (stay (job.vecAway.mono_right (.head (k := 8) (n := 16) (by decide)))),
        job.first])
    (by rw [at8, h.trail.read (stay (job.vecAway.mono_right
      (Part.at_ (s := (V, 16)) 8#64 8 (by dsimp only; decide)))), job.last])
    (by rw [at8]; exact first_access (k := 16) vec job.vecEven 8 (by decide) (by decide))
    (by rw [at8]; exact field_access (k := 16) vec job.vecEven 8#64 8 (by decide) (by decide))
  have inner : StackFrame S 49152 160 (sp - 160#64) :=
    job.frame.callee (BitVec.sub_add_cancel sp 160#64).symm (by decide) (by decide) (by decide)
  have range : laxRange (sp - 160#64) = (sp + 18446744073709502304#64, 49312) := by
    rw [laxRange, BitVec.sub_sub, BitVec.sub_eq_add_neg]
    exact congrArg (fun x : Word => (sp + x, 49312)) (by decide)
  have sigAway : Apart (sp + 18446744073709502304#64, 49312) (sp + 72#64, 64) :=
    SlotsApart.spots (r := (18446744073709502304#64, 49312)) (s := (72#64, 64)) (by decide)
  have keyAway : Apart (sp + 18446744073709502304#64, 49312) (sp + 8#64, 64) :=
    SlotsApart.spots (r := (18446744073709502304#64, 49312)) (s := (8#64, 64)) (by decide)
  have bytes : ShaReply.argument m0 data (word body.length) = body :=
    (h.trail.argument (stay ((job.away.mono job.frame.inside).mono_right (.head
      (BitVec.toNat_ofNat .. ▸ Nat.mod_le _ _))))).trans job.bytes
  have pass : LaxJob p H lib S base cell (sp - 160#64) (sp + 72#64) (verifyRule + 140) encode
      sig := ⟨job.ses, job.held, job.cover, inner,
    job.frame.slot 72#64 64 (by decide),
    by rw [range]; exact sigAway, by decide⟩
  refine .code path1 (parseLax pass (call1.mem ▸ h.work) (by rwa [BitVec.sub_add_cancel]) a0 a1 a2
    job.bound job.read job.away (call1.mem ▸ bytes) fun v site change answer => ?_)
  rw [BitVec.sub_add_cancel] at site
  rw [range, call1.mem] at change
  have h2 := h.step job.frame change fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact verifyLow_slot _ _ (by decide)
  have hold2 : VerifyHold g sp (sp + 72#64) D cell
      (fun j => if j = 8 then sp + 72#64 else r0 j) := fun j mem => by
    dsimp only
    split
    · subst j; rfl
    · refine (hold j mem).trans ?_
      unfold verifyHeld
      split <;> first | contradiction | rfl
  unfold LaxAnswer at answer
  cases pair : Der.parseLax body with
  | none =>
    rw [pair] at answer
    have bad : Ecdsa.verifyEncoded false key body digest = false :=
      Spend.verifyEncoded_of_failed_parse (.inr (by rw [Spend.signatureParses, pair]))
    rw [bad] at next
    obtain ⟨pc2, r2, m2⟩ := v
    obtain ⟨pc3, top3, kept3⟩ := site
    dsimp only at *
    obtain ⟨u3, path3, pc4, mem4, kept4, bit⟩ := verifyBad (r := r2) (job.ses.code h2.work)
      (.inr pc3) answer
    have hold4 : VerifyHold g sp (sp + 72#64) D cell u3.regs := fun j mem =>
      (kept4 j (List.mem_cons_of_mem _ mem)).trans ((kept3 j mem).trans (hold2 j mem))
    exact .code path3 (job.done (mem4 ▸ h2) pc4 ((kept4 2 (by simp)).trans top3)
      (hold4 9 (by simp [CoreSha.saved])) hold4.outer (ok := false) bit next)
  | some value =>
    obtain ⟨r, s⟩ := value
    rw [pair] at answer
    refine job.middle h2 site hold2 answer.1 parsed pair ((change.argument (Clear.apart
      (r := (sp + 8#64, 64)) fun r mem => ?_)).trans keyObj) answer.2 next
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact keyAway
    · exact objectsApart

/-- The tag of a key with a supported shape. -/
private theorem keyTag {tag : UInt8} {rest : List UInt8} (shape : Spend.HasKeyShape (tag :: rest)) :
    KeyTag (tag.toBitVec.zeroExtend 64) (word (tag :: rest).length) := by
  rw [Spend.HasKeyShape, Spend.keySize] at shape
  rw [shape]
  split
  · rename_i h
    rcases h with rfl | rfl <;> simp [KeyTag, word]
  · split
    · rename_i h
      rcases h with rfl | rfl | rfl <;> simp [KeyTag, word]
    · rename_i one two
      rw [ite_eq_right one, ite_eq_right two] at shape
      simp at shape

/-- No key with a supported shape is longer than 65 bytes. -/
theorem keyShort (shape : Spend.HasKeyShape key) : key.length ≤ 65 := by
  cases key with
  | nil => exact Nat.zero_le _
  | cons tag rest =>
    rw [Spend.HasKeyShape, Spend.keySize] at shape
    split_ifs at shape <;> omega

/-- The function computes the reference check. -/
theorem VerifyJob.served
    (job : VerifyJob p H lib S base start cell sp back K D V data encode sig key digest body)
    (work : HeapWork H S base start mine k)
    (call : Calling (sp + 192#64) g start verifyRule back u) (a0 : u.regs 10 = K)
    (a1 : u.regs 11 = D) (a2 : u.regs 12 = V)
    (next : VerifyNext p lib sp back g (Ecdsa.verifyEncoded false key body digest) start post) :
    Served p lib post u := by
  obtain ⟨pc, mem, link, top, kept⟩ := call
  obtain ⟨pc0, r0, m0⟩ := u
  dsimp only at *
  subst pc mem
  have small : key.length ≤ 65 := keyShort job.shape
  have ks := job.held.session job.ses work
  obtain ⟨tag, rest, rfl⟩ : ∃ tag rest, key = tag :: rest := by
    cases key with
    | nil => exact absurd job.shape (by simp [Spend.HasKeyShape])
    | cons tag rest => exact ⟨tag, rest, rfl⟩
  have size : (word (tag :: rest).length).toNat = (tag :: rest).length :=
    X86.Counts.value (by omega)
  have readKey := (ks.stack job.keyStack).1
  have one : Part (K, 1) (K, (tag :: rest).length) := .head (by simp)
  have head : readLE m0 (r0 10) 1 = tag.toBitVec.zeroExtend 64 := by
    have := slice_byte (i := 0) job.keyBytes (by simp)
    rw [a0, Btcd.RiscV.readByte]
    rw [show K + BitVec.ofNat 64 0 = K from BitVec.add_zero K] at this
    rw [this]
    rfl
  obtain ⟨u1, path1, low, call1, b0, b1, b2, b3, keep1, saved1⟩ := verifyEnter
    (len := word (tag :: rest).length) ks.linked (job.frame.room job.ses) top kept link
    (ks.frame job.frame) ks.secp (ks.entryAway.mono job.frame.inside).reads
    (ks.slotAway.mono job.frame.inside).reads
    ⟨Nat.mod_one _, a0 ▸ span_head readKey (by simp)⟩
    (a0 ▸ (job.keyAway.mono_right one).reads) (head ▸ keyTag job.shape)
  rw [a2, a1] at call1
  rw [a0] at b2
  have h1 : VerifyMemory H S base mine k m0 sp (readLE base cell 8) back g low := by
    refine ⟨job.frame.changes work keep1 (by decide), saved1, keep1.parts fun r mem => ?_⟩
    obtain rfl : r = (sp + 136, 56) := by simpa [spots] using mem
    exact ⟨_, List.mem_cons_self, verifyRange_slot _ _ (by decide)⟩
  have ks1 := job.held.session job.ses h1.work
  have objPart : Part (sp + 8#64, 64) (verifyRange sp) := verifyRange_slot _ _ (by decide)
  have keyBytes : ShaReply.argument low K (word (tag :: rest).length) = tag :: rest :=
    (h1.trail.argument (.single (by rw [size]; exact job.keyAway.reads))).trans job.keyBytes
  refine .code path1 (call1.secp (k := .key) job.cover (call1.mem ▸ ks1.secp)
    (job.frame.room job.ses) (by decide) (by decide) b0 ?_ fun v site effect => ?_)
  · simp only [SecpService.needs, b1, b2, b3, size]
    exact ⟨(ks1.stack (objPart.trans job.frame.inside)).2, call1.clearOfCall keyClear, readKey,
      call1.clearOfCall (job.keyAway.mono callPart), (job.keyAway.mono objPart).reads⟩
  · obtain ⟨change, code, status, result⟩ := effect
    rw [call1.secpScratch, b1, call1.mem] at change
    rw [b1, b2, b3, call1.mem, keyBytes] at result
    have h2 := h1.step job.frame change fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact verifyLow_slot _ _ (by decide)
    have hold : VerifyHold g sp V D cell (verifyHeld g sp V D cell) := fun _ _ => rfl
    cases parsed : parseSec1 (tag :: rest) with
    | none =>
      rw [result.zero_iff.mpr parsed] at status
      rw [Spend.verifyEncoded_of_failed_parse (.inl (by
        rw [Spend.keyParses, parsed]; rfl))] at next
      obtain ⟨pc2, r2, m2⟩ := v
      obtain ⟨pc3, top3, kept3⟩ := site
      dsimp only at *
      obtain ⟨u3, path3, pc4, mem4, kept4, bit⟩ := verifyBad (r := r2) (job.ses.code h2.work)
        (.inl pc3) status
      have hold4 : VerifyHold g sp V D cell u3.regs := fun j mem =>
        (kept4 j (List.mem_cons_of_mem _ mem)).trans (kept3 j mem)
      exact .code path3 (job.done (mem4 ▸ h2) pc4 ((kept4 2 (by simp)).trans top3)
        (hold4 9 (by simp [CoreSha.saved])) hold4.outer (ok := false) bit next)
    | some point =>
      obtain ⟨rfl, object⟩ := result
      rw [keyOutput, parsed] at object
      rw [keyCode, Spend.keyParses, parsed] at status
      exact job.second h2 site hold status parsed object next

end BtcLean.Impl.ISA.RV64.CoreSpend
