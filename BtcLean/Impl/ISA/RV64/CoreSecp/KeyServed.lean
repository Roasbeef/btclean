import BtcLean.Impl.ISA.RV64.CoreSecp.FieldNormalize
import BtcLean.Impl.ISA.RV64.CoreSecp.PubkeyParse
import BtcLean.Impl.ISA.RV64.CoreSecp.CLibraryServed

/-!
  # The public key parser of the spend theorems runs its linked code

  The spend theorems assume a reply for each call of `secp256k1_ec_pubkey_parse`. Here the
  linked code gives this reply.

  Checked claims:
  * From a call of the parser that the contract admits, the linked code returns the reply of
    the contract. It needs the contract of `memcpy` and `memset` of the C library.
  * The key object has the representation `secpPoint`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE reg readByte DisjointRead)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Impl.ISA.RV64.Chain (byteLibrary)
open BtcLean.Impl.ISA.RV64.CoreSpend (SecpService secpStack secpScratch AbiEntry ClearOfCall)
open BtcLean.Impl.ISA.Core.SecpParse (keyCode keyOutput)
open BtcLean.Secp256k1

set_option maxRecDepth 100000

/-- The functions that the public key parser runs. -/
def keyFunctions : List Function :=
  [ecPubkeyParse, feImplSetB32Mod, geSetXoVar, pubkeySave, feMulInner, feSqrInner, feSqrt,
    feImplNormalize, feImplNormalizeVar, feImplNormalizesToZero]

/-- The code and the constants of these functions. -/
def keyProgram : Program :=
  ⟨keyFunctions.map (·.code), keyFunctions.flatMap (·.pools)⟩

private theorem in_text {f : Function} (h : f ∈ keyFunctions) : f.code ∈ keyProgram.texts :=
  List.mem_map_of_mem h

private theorem in_pools {f : Function} (h : f ∈ keyFunctions) :
    ∀ e ∈ f.pools, e ∈ keyProgram.pools := fun _ mem => List.mem_flatMap.mpr ⟨f, h, mem⟩

/-- A part of a permitted range is permitted. -/
private theorem part_span {permit : Word → Prop} {a : Word} {n off m : Nat}
    (h : Span permit a n) (le : off + m ≤ n) (ne : 0 < m) :
    Span permit (a + BitVec.ofNat 64 off) m := by
  have fit := h.1
  have room : (a + BitVec.ofNat 64 off).toNat = a.toNat + off := by
    have := a.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := off) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, fun i lt => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.2 _ (by omega)

/-- The stored form of a point. -/
def secpPoint : Point → Vector UInt8 64
  | .affine x y => secpSig x y
  | .infinity => secpSig 0 0

/-- The values of the functions without calls, and of the two functions of the C library. -/
private noncomputable def leafCalls (copy fill : Result) : Calls := fun n =>
  let none : Calls := fun _ _ _ => 0
  match n with
  | 0 => feMulInner.extract.eval none
  | 1 => feSqrInner.extract.eval none
  | 2 => feImplNormalize.extract.eval none
  | 3 => feImplNormalizeVar.extract.eval none
  | 4 => feImplNormalizeWeak.extract.eval none
  | 5 => feImplNormalizesToZero.extract.eval none
  | 6 => feImplNormalizesToZeroVar.extract.eval none
  | 7 => feImplSetB32Mod.extract.eval none
  | 51 => copy
  | 52 => fill
  | _ => fun _ _ => 0

private noncomputable def rootCalls (copy fill : Result) : Calls := fun n =>
  if n = 9 then feSqrt.extract.eval (leafCalls copy fill) else leafCalls copy fill n

/-- The values of all the called functions, with these two functions of the C library. -/
noncomputable def keyCalls (copy fill : Result) : Calls := fun n =>
  if n = 28 then geSetXoVar.extract.eval (rootCalls copy fill)
  else if n = 39 then pubkeySave.extract.eval (leafCalls copy fill)
  else rootCalls copy fill n

private theorem leafField (copy fill : Result) : FieldCalls (leafCalls copy fill) :=
  ⟨feMulInner_multiplies _, feSqrInner_squares _, feImplNormalize_normalizes _,
    feImplNormalizeVar_normalizes _, feImplNormalizeWeak_weakens _,
    feImplNormalizesToZero_testsZero _, feImplNormalizesToZeroVar_testsZero _⟩

/-- What the parsers of public keys need of the called functions. -/
theorem keyCalls_facts {copy : Result} (copies : Copies copy) (fill : Result) :
    FieldCalls (keyCalls copy fill) ∧ ReadsElement (keyCalls copy fill 7) ∧
      LiftsX (keyCalls copy fill 28) ∧ WritesStorage (keyCalls copy fill 39) := by
  have field := leafField copy fill
  have root : FieldCalls (rootCalls copy fill) :=
    ⟨field.mul, field.sqr, field.normal, field.normalVar, field.weak, field.zero, field.zeroVar⟩
  have key : FieldCalls (keyCalls copy fill) :=
    ⟨field.mul, field.sqr, field.normal, field.normalVar, field.weak, field.zero, field.zeroVar⟩
  have takes : TakesRoot (rootCalls copy fill 9) := feSqrt_takesRoot field
  exact ⟨key, feImplSetB32Mod_reads _, geSetXoVar_lifts root takes,
    pubkeySave_writes field copies⟩

private theorem parses {copy fill : Result} (copies : Copies copy) (fills : Fills fill) :
    ParsesPublicKey (ecPubkeyParse.extract.eval (keyCalls copy fill)) :=
  have ⟨field, reads, lifts, writes⟩ := keyCalls_facts copies fill
  ecPubkeyParse_parses field fills reads lifts writes

/-- The linked code serves each function that the parsers of public keys call. -/
theorem callees_serve {p : Permissions} {lib : Library} {g : Nat → Word} {P : Program}
    (text : ∀ f ∈ keyFunctions.tail, f.code ∈ P.texts)
    (pooled : ∀ f ∈ keyFunctions.tail, ∀ e ∈ f.pools, e ∈ P.pools)
    (bytes : lib.Covers (byteLibrary p)) :
    ∀ c ∈ ecPubkeyParse.callees, ∀ q, P.Permitted g q → (∀ x, q.writable x → p.writable x) →
      q.readable = p.readable →
      Serves q lib (P.Loaded g) c (keyCalls copyWords fillWords c.number) := by
  let copy := copyWords
  let fill := fillWords
  let none : Calls := fun _ _ _ => 0
  have leaf (f : Function) (fuel : Nat) (e : Extract) (mem : f ∈ keyFunctions.tail)
      (ok : f.check fuel e = true) (empty : f.callees = [])
      (q : Permissions) (permitted : P.Permitted g q) :
      Serves q lib (P.Loaded g) f.toCallee (e.eval none) :=
    Function.serves ok (text _ mem) (pooled _ mem)
      (fun c h => by rw [empty] at h; cases h) permitted
  have mulMem : feMulInner ∈ keyFunctions.tail := by
    unfold keyFunctions; simp only [List.tail_cons, List.mem_cons, true_or, or_true]
  have sqrMem : feSqrInner ∈ keyFunctions.tail := by
    unfold keyFunctions; simp only [List.tail_cons, List.mem_cons, true_or, or_true]
  have mul := leaf feMulInner _ _ mulMem feMulInner.checked rfl
  have sqr := leaf feSqrInner _ _ sqrMem feSqrInner.checked rfl
  have mulSame : ∀ q, P.Permitted g q → Serves q lib (P.Loaded g)
      feMulInnerSame.toCallee (feMulInner.extract.eval none) := fun q permitted => by
    rw [← feMulInnerSame_extract]
    exact Function.serves feMulInnerSame.checked
      (show feMulInnerSame.code ∈ P.texts from text feMulInner mulMem)
      (show ∀ e ∈ feMulInnerSame.pools, e ∈ P.pools from pooled feMulInner mulMem)
      (fun c h => by cases h) permitted
  have sqrSame : ∀ q, P.Permitted g q → Serves q lib (P.Loaded g)
      feSqrInnerSame.toCallee (feSqrInner.extract.eval none) := fun q permitted => by
    rw [← feSqrInnerSame_extract]
    exact Function.serves feSqrInnerSame.checked
      (show feSqrInnerSame.code ∈ P.texts from text feSqrInner sqrMem)
      (show ∀ e ∈ feSqrInnerSame.pools, e ∈ P.pools from pooled feSqrInner sqrMem)
      (fun c h => by cases h) permitted
  have normal := leaf feImplNormalize _ _ (show _ ∈ keyFunctions.tail by
    unfold keyFunctions; simp only [List.tail_cons, List.mem_cons, true_or, or_true])
    feImplNormalize.checked rfl
  have normalVar := leaf feImplNormalizeVar _ _ (show _ ∈ keyFunctions.tail by
    unfold keyFunctions; simp only [List.tail_cons, List.mem_cons, true_or, or_true])
    feImplNormalizeVar.checked rfl
  have zero := leaf feImplNormalizesToZero _ _ (show _ ∈ keyFunctions.tail by
    unfold keyFunctions; simp only [List.tail_cons, List.mem_cons, true_or, or_true])
    feImplNormalizesToZero.checked rfl
  have read := leaf feImplSetB32Mod _ _ (show _ ∈ keyFunctions.tail by
    unfold keyFunctions; simp only [List.tail_cons, List.mem_cons, true_or, or_true])
    feImplSetB32Mod.checked rfl
  have rootMem : feSqrt ∈ keyFunctions.tail := by
    unfold keyFunctions; simp only [List.tail_cons, List.mem_cons, true_or, or_true]
  have root : ∀ q, P.Permitted g q → Serves q lib (P.Loaded g)
      feSqrt.toCallee (feSqrt.extract.eval (leafCalls copy fill)) := by
    intro q permitted
    refine Function.serves feSqrt.checked (text _ rootMem) (pooled _ rootMem)
      (fun c h r ok _ _ => ?_) permitted
    change c ∈ [feMulInner.toCallee, feMulInnerSame.toCallee, feSqrInner.toCallee,
      feSqrInnerSame.toCallee, feImplNormalizesToZero.toCallee] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact mul r ok
    · exact mulSame r ok
    · exact sqr r ok
    · exact sqrSame r ok
    · exact zero r ok
  have pointMem : geSetXoVar ∈ keyFunctions.tail := by
    unfold keyFunctions; simp only [List.tail_cons, List.mem_cons, true_or, or_true]
  have point : ∀ q, P.Permitted g q → Serves q lib (P.Loaded g)
      geSetXoVar.toCallee (geSetXoVar.extract.eval (rootCalls copy fill)) := by
    intro q permitted
    refine Function.serves geSetXoVar.checked (text _ pointMem) (pooled _ pointMem)
      (fun c h r ok _ _ => ?_) permitted
    change c ∈ [feMulInner.toCallee, feMulInnerSame.toCallee, feSqrInner.toCallee,
      feSqrInnerSame.toCallee, feSqrt.toCallee, feImplNormalizeVar.toCallee] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mul r ok
    · exact mulSame r ok
    · exact sqr r ok
    · exact sqrSame r ok
    · exact root r ok
    · exact normalVar r ok
  have saveMem : pubkeySave ∈ keyFunctions.tail := by
    unfold keyFunctions; simp only [List.tail_cons, List.mem_cons, true_or, or_true]
  have save : ∀ q, P.Permitted g q → (∀ x, q.writable x → p.writable x) →
      q.readable = p.readable → Serves q lib (P.Loaded g)
      pubkeySave.toCallee (pubkeySave.extract.eval (leafCalls copy fill)) := by
    intro q permitted le rd
    refine Function.serves pubkeySave.checked (text _ saveMem) (pooled _ saveMem)
      (fun c h r ok less same => ?_) permitted
    change c ∈ [feImplNormalize.toCallee, feImplNormalizeVar.toCallee, copy64] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact normal r ok
    · exact normalVar r ok
    · exact copy64_serves bytes (fun x w => le x (less x w)) (same.trans rd)
  intro c h q permitted le rd
  change c ∈ [fill64, feImplSetB32Mod.toCallee, geSetXoVar.toCallee, pubkeySave.toCallee,
    feSqrInner.toCallee, feMulInnerSame.toCallee, feImplNormalizesToZero.toCallee] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fill64_serves bytes le rd
  · exact read q permitted
  · exact point q permitted
  · exact save q permitted le rd
  · exact sqr q permitted
  · exact mulSame q permitted
  · exact zero q permitted

/-- The linked code serves each call of the parser. -/
private theorem key_serves {p : Permissions} {lib : Library} {g : Nat → Word}
    (bytes : lib.Covers (byteLibrary p)) (fine : keyProgram.Permitted g p) :
    Serves p lib (keyProgram.Loaded g) ecPubkeyParse.toCallee
      (ecPubkeyParse.extract.eval (keyCalls copyWords fillWords)) := by
  have topMem : ecPubkeyParse ∈ keyFunctions := List.mem_cons_self ..
  exact Function.serves ecPubkeyParse.checked (in_text topMem) (in_pools topMem)
    (callees_serve (fun _ h => in_text (List.mem_of_mem_tail h))
      (fun _ h => in_pools (List.mem_of_mem_tail h)) bytes) fine

/-- The bytes of a key are the tag byte and the bytes after it. -/
private theorem key_bytes (m : Memory) (k len : Word) (n : Nat) (size : len.toNat = n + 1) :
    ShaReply.argument m k len = UInt8.ofBitVec (m k) ::
      List.ofFn (fun i : Fin n => UInt8.ofBitVec (m (k + 1 + BitVec.ofNat 64 i.val))) := by
  have shift (i : Nat) : k + 1 + BitVec.ofNat 64 i = k + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.add_assoc, BitVec.add_comm (1 : Word), BitVec.ofNat_add]
    rfl
  unfold ShaReply.argument
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_cons, List.length_ofFn, size])
    fun i one two => ?_
  rw [List.getElem_ofFn]
  cases i with
  | zero => exact congrArg (fun x => UInt8.ofBitVec (m x)) (BitVec.add_zero k)
  | succ i =>
    rw [List.getElem_cons_succ, List.getElem_ofFn, shift]

/-- The linked parser reads the SEC1 parser of the bytes of the key. -/
private theorem parsed (m : Memory) (k len : Word) :
    publicKey (readLE m k 1) len (quad m (k + 1)) (quad m (k + 33)) =
      parseSec1 (ShaReply.argument m k len) := by
  have tag : readLE m k 1 = BitVec.ofNat 64 (UInt8.ofBitVec (m k)).toNat := by
    rw [readByte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl
  have far : k + 33 = k + 1 + 32 := by
    rw [BitVec.add_assoc]
    rfl
  have size (q : Word) : (ShaReply.argument m q 32).length = 32 := List.length_ofFn ..
  have spec := publicKey_parseSec1 (x := quad m (k + 1)) (y := quad m (k + 33))
    (xs := ShaReply.argument m (k + 1) 32) (ys := ShaReply.argument m (k + 33) 32)
    (size _) (size _) (natOfBytes_argument m _) (natOfBytes_argument m _)
    (UInt8.ofBitVec (m k))
  rw [← tag] at spec
  by_cases short : len = 33
  · subst short
    rw [spec.1, key_bytes m k 33 32 rfl]
    rfl
  by_cases long : len = 65
  · subst long
    rw [spec.2, key_bytes m k 65 64 rfl, far, ← argument_halves]
    rfl
  rw [publicKey, ite_eq_right short, ite_eq_right long]
  have other (n : Nat) (h : len.toNat = n) : n ≠ 33 ∧ n ≠ 65 := by
    refine ⟨fun e => short ?_, fun e => long ?_⟩ <;>
      exact BitVec.eq_of_toNat_eq (by rw [h, e]; rfl)
  rcases h : len.toNat with _ | n
  · have : ShaReply.argument m k len = [] := by
      apply List.eq_nil_of_length_eq_zero
      unfold ShaReply.argument
      rw [List.length_ofFn, h]
    rw [this]
    rfl
  · obtain ⟨one, two⟩ := other _ h
    rw [key_bytes m k len n h, parseSec1, List.length_ofFn,
      ite_eq_right (fun c => one (by omega)), ite_eq_right (fun c => two (by omega))]

/-- The linked code of the public key parser replaces the reply of the contract. -/
theorem key_served {p : Permissions} {lib : Library} {g : Nat → Word}
    {sig : Nat → Nat → Vector UInt8 64} {s : State}
    (bytes : lib.Covers (byteLibrary p)) (fine : keyProgram.Permitted g p)
    (loaded : keyProgram.Loaded g s.mem) (at_ : s.pc = SecpService.key.base)
    (entry : AbiEntry p secpStack s) (needs : SecpService.key.needs p secpPoint sig s) :
    Wide.Leads p lib s fun t => CoreSha.Back s t ∧
      SecpService.key.effect secpPoint sig s t := by
  obtain ⟨writable, clear, -, -, -, output, whole, wholeClear, wholeApart⟩ := needs
  have run := key_serves (lib := lib) bytes fine
  have r1 : reg s.regs 1 = s.regs 1 := rfl
  have small : (5312 : Nat) ≤ secpStack := by decide
  have stack : Span p.readable (s.regs 2 - 5312#64) 5312 ∧
      Span p.writable (s.regs 2 - 5312#64) 5312 :=
    ⟨top_span entry.scratch.1 small (by omega), top_span entry.scratch.2 small (by omega)⟩
  have shapes : ecPubkeyParse.toCallee.shapes = [⟨2, 0, 5312, 16, true⟩, ⟨15, 0, 1, 1, false⟩,
      ⟨15, 1, 64, 1, false⟩, ⟨14, 0, 64, 1, true⟩] := rfl
  let A := ecPubkeyParse.toCallee.place (reg s.regs 1) (reg s.regs)
  have low : Reflect.Shape.start A ⟨2, 0, 5312, 16, true⟩ = s.regs 2 - 5312#64 := by
    change s.regs 2 - 5312#64 + 0#64 = _
    exact BitVec.add_zero _
  have head : Reflect.Shape.start A ⟨15, 0, 1, 1, false⟩ = s.regs 12 := by
    change s.regs 12 + 0#64 = _
    exact BitVec.add_zero _
  have body : Reflect.Shape.start A ⟨15, 1, 64, 1, false⟩ = s.regs 12 + BitVec.ofNat 64 1 := rfl
  have out : Reflect.Shape.start A ⟨14, 0, 64, 1, true⟩ = s.regs 11 := by
    change s.regs 11 + 0#64 = _
    exact BitVec.add_zero _
  have headSpan : Span p.readable (s.regs 12) 1 := by
    have := part_span (off := 0) (m := 1) whole (by omega) (by omega)
    rwa [show s.regs 12 + BitVec.ofNat 64 0 = s.regs 12 from BitVec.add_zero _] at this
  have bodySpan : Span p.readable (s.regs 12 + BitVec.ofNat 64 1) 64 :=
    part_span whole (by omega) (by omega)
  have apartHead : DisjointRead (s.regs 11) 64 (s.regs 12) 1 := by
    intro j lt
    exact wholeApart j (by omega)
  have apartBody : DisjointRead (s.regs 11) 64 (s.regs 12 + BitVec.ofNat 64 1) 64 :=
    wholeApart.field 1 64 (by omega)
  have clearHead : DisjointRead (s.regs 2 - 5312#64) 5312 (s.regs 12) 1 := by
    intro j lt
    exact stack_apart wholeClear small j (by omega)
  have clearBody : DisjointRead (s.regs 2 - 5312#64) 5312 (s.regs 12 + BitVec.ofNat 64 1) 64 :=
    (stack_apart wholeClear small).field 1 64 (by omega)
  have layout : Reflect.Layout A p ecPubkeyParse.toCallee.shapes := by
    rw [shapes]
    have fit0 : Reflect.Shape.Fits A p ⟨2, 0, 5312, 16, true⟩ := by
      refine ⟨low ▸ stack.1, fun _ => low ▸ stack.2, ?_⟩
      rw [low]
      have := entry.aligned
      change (s.regs 2 - 5312#64).toNat % 16 = 0
      bv_omega
    have fit1 : Reflect.Shape.Fits A p ⟨15, 0, 1, 1, false⟩ :=
      ⟨head ▸ headSpan, fun h => (nomatch h), Nat.mod_one _⟩
    have fit2 : Reflect.Shape.Fits A p ⟨15, 1, 64, 1, false⟩ :=
      ⟨body ▸ bodySpan, fun h => (nomatch h), Nat.mod_one _⟩
    have fit3 : Reflect.Shape.Fits A p ⟨14, 0, 64, 1, true⟩ :=
      ⟨out ▸ output, fun _ => out ▸ writable, Nat.mod_one _⟩
    refine ⟨fun i shape at' => ?_, fun i j one two at' at'' ne writes => ?_⟩
    · match i, at' with
      | 0, h => cases h; exact fit0
      | 1, h => cases h; exact fit1
      | 2, h => cases h; exact fit2
      | 3, h => cases h; exact fit3
    · match i, j, at', at'', ne with
      | 0, 0, _, _, ne => exact absurd rfl ne
      | 3, 3, _, _, ne => exact absurd rfl ne
      | 1, _, h, _, _ => cases h; cases writes
      | 2, _, h, _, _ => cases h; cases writes
      | 0, 1, h, h', _ =>
        cases h; cases h'
        rw [low, head]
        exact clearHead
      | 0, 2, h, h', _ =>
        cases h; cases h'
        rw [low, body]
        exact clearBody
      | 0, 3, h, h', _ =>
        cases h; cases h'
        rw [low, out]
        exact stack_apart clear small
      | 3, 0, h, h', _ =>
        cases h; cases h'
        rw [low, out]
        exact object_apart clear small
      | 3, 1, h, h', _ =>
        cases h; cases h'
        rw [out, head]
        exact apartHead
      | 3, 2, h, h', _ =>
        cases h; cases h'
        rw [out, body]
        exact apartBody
  have equal : ecPubkeyParse.toCallee.Same (reg s.regs) :=
    ⟨fun _ mem => (nomatch mem), fun _ mem => (nomatch mem)⟩
  refine (run s at_ entry.link loaded equal layout).mono ?_
  rintro t ⟨pc, -, done⟩
  -- the arguments and the results
  have args : ecPubkeyParse.toCallee.args (reg s.regs) s.mem =
      readLE s.mem (s.regs 12) 1 ::
        (quad s.mem (s.regs 12 + 1) ++ quad s.mem (s.regs 12 + 33) ++ [s.regs 13]) := by
    have far : s.regs 12 + 1 + 32 = s.regs 12 + 33 := by
      rw [BitVec.add_assoc]
      rfl
    change [readLE s.mem (s.regs 12 + 0#64 + 0#64) 1] ++
      (((List.range 8).map fun k =>
        readLE s.mem (s.regs 12 + 1#64 + BitVec.ofNat 64 (8 * k)) 8) ++ ([] ++ [])) ++
          [s.regs 13] = _
    rw [BitVec.add_zero, BitVec.add_zero, List.append_nil, List.append_nil, eight_words]
    change [readLE s.mem (s.regs 12) 1] ++ (quad s.mem (s.regs 12 + 1) ++
      quad s.mem (s.regs 12 + 1 + 32)) ++ [s.regs 13] = _
    rw [far]
    rfl
  have outs : ecPubkeyParse.toCallee.outs (reg s.regs) t.mem (reg t.regs) =
      quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) ++ [t.regs 10] := by
    change [] ++ ([] ++ (((List.range 8).map fun k =>
      readLE t.mem (s.regs 11 + 0#64 + BitVec.ofNat 64 (8 * k)) 8) ++ [])) ++ [t.regs 10] = _
    rw [List.nil_append, List.nil_append, List.append_nil, BitVec.add_zero, eight_words]
  have results (j : Nat) (x : Word)
      (h : (quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) ++ [t.regs 10])[j]? = some x) :
      x = ecPubkeyParse.extract.eval (keyCalls copyWords fillWords)
        (ecPubkeyParse.toCallee.args (reg s.regs) s.mem) j :=
    done.outs j x (outs ▸ h)
  rw [args] at results
  have byte : (readLE s.mem (s.regs 12) 1).toNat < 256 := by
    rw [readByte, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (s.mem (s.regs 12)).isLt
  have report := parses copyWords_copies fillWords_fills (readLE s.mem (s.regs 12) 1) (s.regs 13)
    (quad s.mem (s.regs 12 + 1)) (quad s.mem (s.regs 12 + 33)) rfl rfl byte
  rw [parsed] at report
  have status := results 8 _ rfl
  have row : Secp.row (ecPubkeyParse.extract.eval (keyCalls copyWords fillWords)) 8
      (readLE s.mem (s.regs 12) 1 ::
        (quad s.mem (s.regs 12 + 1) ++ quad s.mem (s.regs 12 + 33) ++ [s.regs 13])) =
        quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) := by
    change (List.range 8).map _ = [readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8,
      readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8]
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [← results 0 _ rfl, ← results 1 _ rfl, ← results 2 _ rfl, ← results 3 _ rfl,
      ← results 4 _ rfl, ← results 5 _ rfl, ← results 6 _ rfl, ← results 7 _ rfl]
  rw [← status, row] at report
  -- the reply of the contract
  have reply : t.regs 10 = BitVec.ofNat 64
        (keyCode (ShaReply.argument s.mem (s.regs 12) (s.regs 13))) ∧
      ShaReply.argument t.mem (s.regs 11) 64 =
        keyOutput secpPoint (ShaReply.argument s.mem (s.regs 12) (s.regs 13)) := by
    unfold keyCode keyOutput Spend.keyParses
    generalize parseSec1 (ShaReply.argument s.mem (s.regs 12) (s.regs 13)) = result at report ⊢
    have zeros : secpPoint .infinity = secpSig 0 0 := rfl
    have none_ : (secpSig 0 0).toList = Core.SecpParse.zero := by decide +kernel
    match result, report with
    | none, ⟨code, zeroed⟩ =>
      have one : quad t.mem (s.regs 11) = [0, 0, 0, 0] := congrArg (List.take 4) zeroed
      have two : quad t.mem (s.regs 11 + 32) = [0, 0, 0, 0] := congrArg (List.drop 4) zeroed
      refine ⟨code, none_ ▸ (argument_secpSig (by decide) (by decide)).mpr ⟨?_, ?_⟩⟩
      · rw [one]; rfl
      · rw [two]; rfl
    | some .infinity, ⟨_, stored⟩ => exact stored.elim
    | some (.affine x y), ⟨code, one, two⟩ =>
      change limbs 64 (quad t.mem (s.regs 11)) = x at one
      change limbs 64 (quad t.mem (s.regs 11 + 32)) = y at two
      have bound (q : Word) : limbs 64 (quad t.mem q) < 2 ^ 256 :=
        scalar_lt (n := 4) (xs := quad t.mem q) rfl
      refine ⟨code, (argument_secpSig (one ▸ bound _) (two ▸ bound _)).mpr ⟨one, two⟩⟩
  -- the return and the memory
  have back : CoreSha.Back s t := by
    refine ⟨pc.trans r1, done.kept 2 (by decide), fun j mem => ?_⟩
    have all : ∀ j ∈ CoreSha.saved, j ∈ ecPubkeyParse.kept ∧ j ≠ 0 := by decide
    have := done.kept j (all j mem).1
    unfold reg at this
    rwa [ite_eq_right (all j mem).2, ite_eq_right (all j mem).2] at this
  have frame : Changes [secpScratch s, (s.regs 11, 64)] s.mem t.mem := by
    intro x away
    refine done.rest x fun shape mem writes => ?_
    rw [shapes] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · change 5312 ≤ (x - (s.regs 2 - 5312#64 + 0#64)).toNat
      rw [BitVec.add_zero]
      exact outside_top small (away _ (List.mem_cons_self ..))
    · cases writes
    · cases writes
    · change 64 ≤ (x - (s.regs 11 + 0#64)).toNat
      rw [BitVec.add_zero]
      exact away (s.regs 11, 64) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  exact ⟨back, frame, _, reply.1, rfl, reply.2⟩

end BtcLean.Impl.ISA.RV64.CoreSecp
