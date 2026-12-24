import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.RV64.EcdsaCall
import BtcLean.Impl.ISA.RV64.LegacyEnv
import BtcLean.Impl.ISA.RV64.RemovalSite

/-!
  # The surroundings of one RV64 base signature check

  The Verify method of btcd's base verifier removes the signature from the
  script code, computes the legacy signature hash and calls ECDSA. This module
  names the addresses of one call and the facts that all three steps rely on.
  The script code is arbitrary.

  Checked claims:
  * The facts survive every step that spares the bytes outside the stack area.
  * They give the entry condition of removeSignature and of
    calcSignatureHash.
-/

namespace BtcLean.Impl.ISA.RV64.BaseVerify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned)

/-- The addresses and the index of one call. -/
structure Call where
  /-- The base of the 160-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word
  /-- The base verifier. -/
  ptr : Word
  /-- The script engine. -/
  vm : Word
  /-- The first byte of the script code. -/
  src : Word
  /-- The capacity of the script slice. -/
  cap : Nat
  /-- The first byte of the signature. -/
  sig : Word
  /-- The first byte of the signature without its hash type. -/
  der : Word
  /-- The capacity of that slice. -/
  derCap : Nat
  /-- The first byte of the public key. -/
  key : Word
  /-- The capacity of the key slice. -/
  keyCap : Nat
  /-- The signed input. -/
  index : Nat

/-- The stack area of the call. The hash routine needs 240 bytes for its
frame, and the depth covers the hash and the ECDSA call below it. -/
def Call.area (c : Call) (S V : Service) : StackArea := ⟨c.sp, 240 + S.depth + V.depth, 176⟩

/-- All linked code of the call. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64BaseSigVerifierVerifyBase, btcdRV64BaseSigVerifierVerify),
    (btcdRV64CheckSignatureBase, btcdRV64CheckSignature),
    (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck),
    (btcdRV64ECDSAVerifyBase, btcdRV64ECDSAVerify)] ++ (Removal.texts ++ Legacy.texts)

/-- The facts of one call that do not depend on the memory. -/
structure Frame (p : Permissions) (H : GoHeap) (S V : Service) (c : Call) (size width : Nat) :
    Prop where
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The frame, the receiver, the engine and the goroutine are aligned. -/
  aligned : c.sp.toNat % 8 = 0 ∧ c.ptr.toNat % 8 = 0 ∧ c.vm.toNat % 8 = 0 ∧
    (c.thread + 16).toNat % 8 = 0
  /-- The stack area is available. -/
  held : (c.area S V).Held p H
  /-- The hash call covers the frames of the earlier steps. -/
  deep : 296 ≤ S.depth
  /-- The script fits its capacity, which is a valid Go slice capacity. -/
  room : size ≤ c.cap ∧ c.cap < 2 ^ 63
  /-- The script length is in the range of the byte routines. -/
  small : size < 2 ^ 31
  /-- The signature is within the element limit. -/
  limit : width ≤ 520
  /-- All linked code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size

/-- The fields of the base verifier. -/
structure Receiver (c : Call) (code sig key : List UInt8) (method : UInt8) (m : Memory) :
    Prop where
  /-- The engine. -/
  engine : readLE m c.ptr 8 = c.vm
  /-- The whole signature. -/
  sigAt : readLE m (c.ptr + 8) 8 = c.sig ∧ readLE m (c.ptr + 16) 8 = word sig.length
  /-- The signature without its hash type. -/
  derAt : readLE m (c.ptr + 32) 8 = c.der ∧ readLE m (c.ptr + 40) 8 = word sig.dropLast.length ∧
    readLE m (c.ptr + 48) 8 = word c.derCap
  /-- The public key. -/
  keyAt : readLE m (c.ptr + 56) 8 = c.key ∧ readLE m (c.ptr + 64) 8 = word key.length ∧
    readLE m (c.ptr + 72) 8 = word c.keyCap
  /-- The script code. -/
  scriptAt : readLE m (c.ptr + 80) 8 = c.src ∧ readLE m (c.ptr + 88) 8 = word code.length ∧
    readLE m (c.ptr + 96) 8 = word c.cap
  /-- The hash type. -/
  method : readLE m (c.ptr + 104) 4 = method.toBitVec.zeroExtend 64

/-- The memory facts that hold during the whole call. The signature cache is
off. -/
structure Env (p : Permissions) (H : GoHeap) (S V : Service) (c : Call)
    (code sig key : List UInt8) (method : UInt8) (m : Memory) : Prop where
  /-- The runtime's view of the stack. -/
  used : (c.area S V).Used H m
  /-- The stack bound of the goroutine. -/
  guard : Span ((c.area S V).Input p H m) (c.thread + 16) 8
  /-- The stack has room. -/
  bound : (readLE m (c.thread + 16) 8).toNat + (240 + S.depth + V.depth) ≤ c.sp.toNat
  /-- The base verifier belongs to the caller. -/
  object : Span ((c.area S V).Input p H m) c.ptr 112
  /-- Its fields. -/
  receiver : Receiver c code sig key method m
  /-- The script bytes. -/
  scriptAt : Span ((c.area S V).Input p H m) c.src code.length ∧ Stored c.src code m
  /-- The signature bytes. -/
  sigAt : Span ((c.area S V).Input p H m) c.sig sig.length ∧ Stored c.sig sig m
  /-- The signature bytes without the hash type. -/
  derAt : Span ((c.area S V).Input p H m) c.der sig.dropLast.length ∧ Stored c.der sig.dropLast m
  /-- The key bytes. -/
  keyAt : Span ((c.area S V).Input p H m) c.key key.length ∧ Stored c.key key m
  /-- The signature slice and the key slice fit their capacities, which are
  valid Go slice capacities. -/
  caps : (sig.dropLast.length ≤ c.derCap ∧ c.derCap < 2 ^ 63) ∧
    key.length ≤ c.keyCap ∧ c.keyCap < 2 ^ 63
  /-- The key is within the element limit. -/
  short : key.length ≤ 520
  /-- The transaction inside the engine. -/
  tx : Spans ((c.area S V).Input p H m) m (c.vm + 8)
  /-- Its parts are aligned. -/
  lined : Aligned m (c.vm + 8)
  /-- The signed input. -/
  index : Span ((c.area S V).Input p H m) (c.vm + 72) 8 ∧ readLE m (c.vm + 72) 8 = word c.index
  /-- The signature cache is nil. -/
  cache : Span ((c.area S V).Input p H m) (c.vm + 88) 8 ∧ readLE m (c.vm + 88) 8 = 0
  /-- The pointer to the opcode table. -/
  slot : Span ((c.area S V).Input p H m) btcdRV64Slot 8
  /-- The opcode table. -/
  records : Span ((c.area S V).Input p H m) btcdRV64OpcodesBase (256 * 32)
  /-- The table of success opcodes. -/
  hits : Span ((c.area S V).Input p H m) btcdRV64SuccessBase 256
  /-- The opcode tables hold their initial values. -/
  tables : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The write barrier is off. -/
  barrier : Span ((c.area S V).Input p H m) btcdRV64Barrier 4 ∧ readLE m btcdRV64Barrier 4 = 0
  /-- The processor flag selects the scalar comparison. -/
  flag : (c.area S V).Input p H m vectorFlag ∧ m vectorFlag = 0
  /-- The type descriptors. -/
  types : ∀ t ∈ Legacy.types, Span ((c.area S V).Input p H m) t.1 t.2.size ∧ Mapped t.1 t.2 m
  /-- The code. -/
  loaded : ∀ t ∈ texts, Span (H.Safe c.sp m) t.1 t.2.size ∧ Mapped t.1 t.2 m
  /-- The code and constants of the hash call and of the ECDSA call. -/
  image : (∀ x, S.image x → (c.area S V).Input p H m x ∧ m x = S.bytes x) ∧
    ∀ x, V.image x → (c.area S V).Input p H m x ∧ m x = V.bytes x

variable {p : Permissions} {H : GoHeap} {S V : Service} {c : Call} {code sig key : List UInt8}
  {method : UInt8} {m heap : Memory} {x : Word} {spent size width : Nat} {s : State}

/-- No executable byte lies in the stack area. -/
theorem Frame.text (frame : Frame p H S V c size width) {t : Word × Array (BitVec 8)}
    (mem : t ∈ texts) : Span (c.area S V).Off t.1 t.2.size :=
  ⟨(frame.code t mem).2.1, Deletion.codeApart frame.held.write (frame.code t mem).2⟩

/-- The fields of the verifier depend only on its bytes. -/
theorem Receiver.after (receiver : Receiver c code sig key method m)
    (same : ∀ off n, off + n ≤ 112 → readLE heap (c.ptr + BitVec.ofNat 64 off) n =
      readLE m (c.ptr + BitVec.ofNat 64 off) n) : Receiver c code sig key method heap where
  engine := by
    have eq := same 0 8 (by decide)
    rw [show c.ptr + BitVec.ofNat 64 0 = c.ptr from BitVec.add_zero _] at eq
    exact eq.trans receiver.engine
  sigAt := ⟨(same 8 8 (by decide)).trans receiver.sigAt.1,
    (same 16 8 (by decide)).trans receiver.sigAt.2⟩
  derAt := ⟨(same 32 8 (by decide)).trans receiver.derAt.1,
    (same 40 8 (by decide)).trans receiver.derAt.2.1,
    (same 48 8 (by decide)).trans receiver.derAt.2.2⟩
  keyAt := ⟨(same 56 8 (by decide)).trans receiver.keyAt.1,
    (same 64 8 (by decide)).trans receiver.keyAt.2.1,
    (same 72 8 (by decide)).trans receiver.keyAt.2.2⟩
  scriptAt := ⟨(same 80 8 (by decide)).trans receiver.scriptAt.1,
    (same 88 8 (by decide)).trans receiver.scriptAt.2.1,
    (same 96 8 (by decide)).trans receiver.scriptAt.2.2⟩
  method := (same 104 4 (by decide)).trans receiver.method

/-- Every step keeps the facts of the call. -/
theorem Env.after (env : Env p H S V c code sig key method m)
    (frame : Frame p H S V c size width) (step : (c.area S V).Step H spent m heap) :
    Env p H S V c code sig key method heap := by
  have wide {b : Word} {k : Nat} (h : Span ((c.area S V).Input p H m) b k) :
      Span ((c.area S V).Input p H heap) b k := h.mono fun _ h => h.after step
  have both {b : Word} {bytes : List UInt8}
      (h : Span ((c.area S V).Input p H m) b bytes.length ∧ Stored b bytes m) :
      Span ((c.area S V).Input p H heap) b bytes.length ∧ Stored b bytes heap :=
    ⟨wide h.1, fun i hi => (step.byte (h.1.2 i hi)).trans (h.2 i hi)⟩
  exact {
    used := env.used.after step
    guard := wide env.guard
    bound := by rw [step.read env.guard]; exact env.bound
    object := wide env.object
    receiver := env.receiver.after fun off n fits => step.read (env.object.field off n fits)
    scriptAt := both env.scriptAt
    sigAt := both env.sigAt
    derAt := both env.derAt
    keyAt := both env.keyAt
    caps := env.caps
    short := env.short
    tx := Legacy.spans_mono (fun _ h => h.after step) (env.tx.kept fun _ => step.byte)
    lined := Legacy.aligned_after (fun _ => step.byte) env.tx env.lined
    index := ⟨wide env.index.1, (step.read env.index.1).trans env.index.2⟩
    cache := ⟨wide env.cache.1, (step.read env.cache.1).trans env.cache.2⟩
    slot := wide env.slot
    records := wide env.records
    hits := wide env.hits
    tables := Separators.tables_kept (fun _ => step.byte) env.slot env.records env.hits env.tables
    barrier := ⟨wide env.barrier.1, (step.read env.barrier.1).trans env.barrier.2⟩
    flag := ⟨env.flag.1.after step, (step.byte env.flag.1).trans env.flag.2⟩
    types := fun t mem => ⟨wide (env.types t mem).1, fun i hi =>
      (step.byte ((env.types t mem).1.2 i hi)).trans ((env.types t mem).2 i hi)⟩
    loaded := fun t mem => by
      obtain ⟨span, image⟩ := env.loaded t mem
      exact ⟨span.mono fun _ safe => safe.grown step.grown, fun i hi =>
        (step.kept _ (span.2 i hi) ((frame.text mem).2 i hi)).trans (image i hi)⟩
    image := ⟨fun x mem => ⟨(env.image.1 x mem).1.after step,
        (step.byte (env.image.1 x mem).1).trans (env.image.1 x mem).2⟩,
      fun x mem => ⟨(env.image.2 x mem).1.after step,
        (step.byte (env.image.2 x mem).1).trans (env.image.2 x mem).2⟩⟩ }

/-- The addresses of the call of removeSignature. -/
def Call.removal (c : Call) : Removal.Call :=
  ⟨c.sp - word 56, c.thread, btcdRV64BaseSigVerifierVerifyBase + 54, c.src, c.cap, c.sig⟩

/-- The addresses of the call of calcSignatureHash for a script in a slice. -/
def Call.legacy (c : Call) (buf : Word) (cap : Nat) : Legacy.Call :=
  ⟨c.sp - word 240, c.thread, btcdRV64BaseSigVerifierVerifyBase + 76, buf, cap, c.vm + 8, c.index⟩

private theorem removal_text {t : Word × Array (BitVec 8)} (mem : t ∈ Removal.texts) :
    t ∈ texts := List.mem_append_right _ (List.mem_append_left _ mem)

private theorem legacy_text {t : Word × Array (BitVec 8)} (mem : t ∈ Legacy.texts) :
    t ∈ texts := List.mem_append_right _ (List.mem_append_right _ mem)

/-- The area of removeSignature lies inside the area of the call. -/
theorem Call.removal_fits (c : Call) (S V : Service) (deep : 296 ≤ S.depth) :
    56 + 128 ≤ (c.area S V).depth ∧ 96 ≤ 56 + (c.area S V).top := by
  constructor
  · change 56 + 128 ≤ 240 + S.depth + V.depth
    omega
  change 96 ≤ 56 + 176
  decide

/-- The area of calcSignatureHash lies inside the area of the call. -/
theorem Call.legacy_fits (c : Call) (S V : Service) :
    240 + S.depth ≤ (c.area S V).depth ∧ 296 ≤ 240 + (c.area S V).top := by
  constructor
  · change 240 + S.depth ≤ 240 + S.depth + V.depth
    omega
  change 296 ≤ 240 + 176
  decide

private theorem lower_aligned {k : Nat} (frame : Frame p H S V c size width) (even : k % 8 = 0)
    (deep : k ≤ 240) : (c.sp - word k).toNat % 8 = 0 := by
  have low : H.floor + (240 + S.depth + V.depth) ≤ c.sp.toNat := frame.held.deep
  have sp := frame.aligned.1
  rw [StackArea.below_nat (by omega)]
  omega

/-- The permissions of the call of removeSignature. -/
theorem Frame.removal (frame : Frame p H S V c size width) :
    Removal.Frame p H c.removal size width := by
  obtain ⟨deep, fits⟩ := c.removal_fits S V frame.deep
  exact {
    even := show (btcdRV64BaseSigVerifierVerifyBase + 54 : Word) &&& ~~~1 =
      btcdRV64BaseSigVerifierVerifyBase + 54 by decide
    aligned := lower_aligned frame (by decide) (by decide)
    held := frame.held.callee deep fits
    guard := frame.aligned.2.2.2
    room := frame.room
    small := frame.small
    limit := frame.limit
    code := fun t mem => frame.code t (removal_text mem) }

/-- The facts of the call of removeSignature. -/
theorem Env.removal (env : Env p H S V c code sig key method m)
    (frame : Frame p H S V c size width) : Removal.Env p H c.removal code sig m := by
  obtain ⟨deep, fits⟩ := c.removal_fits S V frame.deep
  have low : H.floor + (240 + S.depth + V.depth) ≤ c.sp.toNat := frame.held.deep
  have wide {b : Word} {k : Nat} (h : Span ((c.area S V).Input p H m) b k) :
      Span (c.removal.area.Input p H m) b k := h.mono fun _ h => h.callee frame.held deep fits
  have byte : (btcdRV64ByteTypeBase, btcdRV64ByteType) ∈ Legacy.types := .head _
  exact {
    used := env.used.callee frame.held (by omega) fits
    guard := wide env.guard
    bound := by
      have bound := env.bound
      have := frame.deep
      change (readLE m (c.thread + 16) 8).toNat + 128 ≤ (c.sp - word 56).toNat
      rw [StackArea.below_nat (by omega)]
      omega
    script := wide env.scriptAt.1
    bytes := env.scriptAt.2
    owned := wide env.sigAt.1
    payload := env.sigAt.2
    flag := ⟨env.flag.1.callee frame.held deep fits, env.flag.2⟩
    type := ⟨wide (env.types _ byte).1, (env.types _ byte).2⟩
    loaded := fun t mem => ⟨(env.loaded t (removal_text mem)).1.mono fun _ safe =>
      frame.held.safe safe (by omega), (env.loaded t (removal_text mem)).2⟩ }

/-- The permissions of the call of calcSignatureHash. -/
theorem Frame.legacy {buf : Word} {cap n : Nat} (frame : Frame p H S V c size width)
    (room : n ≤ cap ∧ cap < 2 ^ 63) (small : n < 2 ^ 31) :
    Legacy.Frame p H S (c.legacy buf cap) n := by
  obtain ⟨deep, fits⟩ := c.legacy_fits S V
  have held := frame.held.callee deep fits
  exact {
    even := show (btcdRV64BaseSigVerifierVerifyBase + 76 : Word) &&& ~~~1 =
      btcdRV64BaseSigVerifierVerifyBase + 76 by decide
    aligned := lower_aligned frame (by decide) (by decide)
    deep := ⟨frame.deep, held.deep⟩
    write := held.write
    read := held.read
    records := held.records
    guard := frame.aligned.2.2.2
    room := room
    small := small
    code := fun t mem => frame.code t (legacy_text mem) }

/-- The facts of the call of calcSignatureHash. -/
theorem Env.legacy {buf : Word} {cap : Nat} {result : List UInt8}
    (env : Env p H S V c code sig key method m) (frame : Frame p H S V c size width)
    (own : Span ((c.area S V).Input p H m) buf result.length) (bytes : Stored buf result m) :
    Legacy.Env p H S (c.legacy buf cap) result m := by
  obtain ⟨deep, fits⟩ := c.legacy_fits S V
  have low : H.floor + (240 + S.depth + V.depth) ≤ c.sp.toNat := frame.held.deep
  have each {x : Word} (h : (c.area S V).Input p H m x) :
      Legacy.Input p H S (c.legacy buf cap) m x := by
    have h := h.callee frame.held deep fits
    exact ⟨h.read, h.away, h.safe⟩
  have wide {b : Word} {k : Nat} (h : Span ((c.area S V).Input p H m) b k) :
      Span (Legacy.Input p H S (c.legacy buf cap) m) b k := h.mono fun _ => each
  have used : ((c.area S V).callee 240 S.depth 296).Used H m :=
    env.used.callee frame.held (by omega) fits
  exact {
    area := used.area
    whole := used.whole
    guard := wide env.guard
    bound := by
      have bound := env.bound
      change (readLE m (c.thread + 16) 8).toNat + S.depth ≤ (c.sp - word 240).toNat
      rw [StackArea.below_nat (by omega)]
      omega
    script := wide own
    bytes := bytes
    slot := wide env.slot
    records := wide env.records
    hits := wide env.hits
    tables := env.tables
    barrier := ⟨wide env.barrier.1, env.barrier.2⟩
    types := fun t mem => ⟨wide (env.types t mem).1, (env.types t mem).2⟩
    loaded := fun t mem => ⟨(env.loaded t (legacy_text mem)).1.mono fun _ safe =>
      frame.held.safe safe (by omega), (env.loaded t (legacy_text mem)).2⟩
    image := fun x mem => ⟨each (env.image.1 x mem).1, (env.image.1 x mem).2⟩
    tx := Legacy.spans_mono (fun _ => each) env.tx
    lined := env.lined }

end BtcLean.Impl.ISA.RV64.BaseVerify
