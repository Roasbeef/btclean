import BtcLean.Impl.ISA.RV64.ExecuteDerBody
import BtcLean.Impl.ISA.RV64.ExecuteDerBox
import BtcLean.Impl.ISA.RV64.ExecuteDerReject
import BtcLean.Impl.ISA.RV64.ExecuteDerReturn
import BtcLean.Impl.ISA.RV64.ParseEnv
import BtcLean.Script.Spend.Reconcile

/-!
  # The RV64 encoding checks for any signature and key

  btcd checks the encoding of the signature under DERSIG. Its other encoding
  checks belong to policy flags, which consensus never sets. The signature and
  the key are arbitrary up to the element limit.

  Checked claims:
  * Every run of the signature check returns nil or the script error of the
    first broken DER rule.
  * Every run of the key check returns nil.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (DerFailure ErrorAt)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {thread vm back ptr : Word}
  {flags : Script.Flags} {m heap : Memory} {spent : Nat} {sig : List UInt8} {s t : State}

/-- The registers at the entry of either check. The slice is the signature
without its hash type, or the key. -/
structure Asked (base : Word) (a : StackArea) (thread vm back ptr : Word) (size : Nat)
    (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = base
  /-- The return link. -/
  link : s.regs 1 = back
  /-- The link is even. -/
  even : back &&& ~~~1 = back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = a.sp + 48
  /-- The goroutine. -/
  goroutine : s.regs 27 = thread
  /-- The engine. -/
  engine : s.regs 10 = vm
  /-- The slice. -/
  slice : s.regs 11 = ptr ∧ s.regs 12 = word size

/-- A byte of an object that the runtime handed out between two memories, and
that the program may read. -/
structure Fresh (p : Permissions) (H : GoHeap) (m heap : Memory) (x : Word) : Prop where
  /-- The byte can be read. -/
  read : p.readable x
  /-- It was free before. -/
  free : ¬H.live m x
  /-- It is now in use. -/
  live : H.live heap x

/-- An error value in two registers after some steps: nil, or a script error
in a new heap object. -/
def Outcome (p : Permissions) (H : GoHeap) (fault : Option DerFailure) (tag value : Word)
    (m heap : Memory) : Prop :=
  match fault with
  | none => tag = 0 ∧ value = 0
  | some fault => tag = btcdRV64ErrorITabBase ∧ value.toNat % 8 = 0 ∧
      Span (Fresh p H m heap) value 24 ∧
      ErrorAt heap value (word fault.code) fault.message.1 fault.message.2.2

/-- The state after the return of a check. -/
structure Checked (p : Permissions) (H : GoHeap) (a : StackArea) (thread back : Word)
    (fault : Option DerFailure) (spent : Nat) (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = a.sp + 48
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = thread
  /-- The error value. -/
  outcome : Outcome p H fault (t.regs 10) (t.regs 11) m t.mem
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m t.mem
  /-- The slot of the caller's own link is unchanged. -/
  link : ∀ i < 8, t.mem (a.sp + word (48 + i)) = m (a.sp + word (48 + i))

/-- The state after the prologue of either check. -/
structure Begun (H : GoHeap) (a : StackArea) (thread vm back ptr : Word) (flags : Script.Flags)
    (size : Nat) (base : Word) (m : Memory) (t : State) : Prop where
  /-- Execution is at the first flag test. -/
  pc : t.pc = base + 46
  /-- The stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = thread
  /-- The flags. -/
  bits : t.regs 5 = flagWord flags
  /-- The slice. -/
  slice : t.regs 11 = ptr ∧ t.regs 12 = word size
  /-- The saved link. -/
  link : readLE t.mem a.sp 8 = back
  /-- Only the stack area changed. -/
  step : a.Step H 0 m t.mem
  /-- The slot of the caller's own link is unchanged. -/
  caller : ∀ i < 8, t.mem (a.sp + word (48 + i)) = m (a.sp + word (48 + i))

/-- The prologue saves the link and loads the flags. -/
theorem Asked.begin {base : Word} {bytes : Array (BitVec 8)} {size : Nat}
    (site : PolicySite base bytes) (mem : (base, bytes) ∈ texts)
    (asked : Asked base a thread vm back ptr size s) (world : World p H a thread vm flags s.mem)
    (place : Place p H a thread vm) (top : 72 ≤ a.top) :
    CheckedArrives p s (Begun H a thread vm back ptr flags size base s.mem) := by
  have held := place.held
  have lined := place.aligned
  have bound := world.bound
  have write : Span p.writable a.sp 72 := by
    simpa using held.high (off := 0) (n := 72) held.write (by omega)
  have high := write.1
  obtain ⟨u, path, pc, sp, g, bits, _, u11, u12, _, umem⟩ := site.load (sp := a.sp)
    (bits := flagWord flags) asked.pc (world.loaded _ mem).2 (place.code _ mem)
    (Deletion.codeApart write (place.code _ mem).2) write lined.1 asked.stack
    (by rw [asked.goroutine]; exact ⟨lined.2.1, world.guard.mono fun _ h => h.read⟩)
    (by
      rw [asked.goroutine, BitVec.toNat_add]
      simp only [BitVec.reduceToNat]
      omega)
    (by rw [asked.engine]; exact ⟨by omega, world.flags.1.mono fun _ h => h.read⟩)
    (by rw [asked.engine]; exact world.flags.2)
    (by
      rw [asked.engine]
      simpa [word] using held.apart (off := 0) (n := 72) (world.flags.1.mono fun _ h => h.away)
        (by omega))
  refine ⟨u, path, ?_⟩
  have writes : Changes [(a.sp, 8), (a.sp + 64, 8)] s.mem u.mem := by
    rw [umem]
    have one := Changes.store (rs := [(a.sp, 8), (a.sp + 64, 8)]) (width := 8) (off := 0)
      (.head _) (by decide) (rfl : a.sp + 0 = _) s.mem (s.regs 1)
    exact one.trans (.store (off := 0) (.tail _ (.head _)) (by decide)
      (BitVec.add_zero _).symm _ _)
  exact {
    pc := pc
    stack := sp
    thread := g.trans asked.goroutine
    bits := bits
    slice := ⟨u11.trans asked.slice.1, u12.trans asked.slice.2⟩
    link := by
      have first : readLE u.mem (a.sp + 0) 8 = back := by
        rw [umem, policySpills, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
        exact (Scan.read_eight _ _ _).trans asked.link
      rwa [show a.sp + (0 : Word) = a.sp from BitVec.add_zero _] at first
    step := .stack held fun x off => writes x fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact held.off_base off (by omega)
      exact held.off_high (off := 64) (n := 8) off (by omega)
    caller := fun i hi => writes _ fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;>
        simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
          BitVec.reduceToNat] <;> omega }

/-- Under consensus flags the key check returns nil. -/
theorem keyEncoding_run {size : Nat}
    (asked : Asked btcdRV64CheckPubKeyEncodingBase a thread vm back ptr size s)
    (world : World p H a thread vm flags s.mem) (place : Place p H a thread vm)
    (top : 72 ≤ a.top) : Served p lib (Checked p H a thread back none 0 s.mem) s := by
  have mem : (btcdRV64CheckPubKeyEncodingBase, btcdRV64CheckPubKeyEncoding) ∈ texts :=
    .tail _ (.head _)
  refine Served.block (asked.begin (.inr ⟨rfl, rfl⟩) mem world place top) fun t begun => ?_
  have next := world.after place begun.step
  have read : Span p.readable a.sp 8 := by
    simpa [word] using place.held.high (off := 0) (n := 8) place.held.read (by omega)
  obtain ⟨_, _, strict, witness⟩ := flagWord_bits flags
  have ret := keyMasksWith (r := t.regs) (next.loaded _ mem).2 (place.code _ mem) begun.bits
    ⟨strict, fun h => absurd h (by decide), fun _ => witness⟩ begun.stack begun.link asked.even
    ⟨place.aligned.1, read⟩
  rw [← begun.pc] at ret
  obtain ⟨_, u, path, _, jump, pc, sp, g, umem, tag, value⟩ := ret
  refine .code (path.tail jump) (.done ?_)
  exact {
    pc := pc
    stack := sp
    thread := g.trans begun.thread
    outcome := ⟨tag, value⟩
    step := by rw [umem]; exact begun.step
    link := by rw [umem]; exact begun.caller }

/-- The first broken DER rule of a signature, when DERSIG applies. -/
def fault (flags : Script.Flags) (sig : List UInt8) : Option DerFailure :=
  if flags.derSig then DerFailure.classify sig else none

/-- The three length branches and the content checks give the first broken
rule. -/
private theorem Begun.classify (begun : Begun H a thread vm back ptr flags (sig.length - 1)
      btcdRV64CheckSignatureEncodingBase m t) (world : World p H a thread vm flags m)
    (place : Place p H a thread vm) (bytes : Bytes p H a m ptr sig) (on : flags.derSig = true)
    (limit : sig.length ≤ 520) :
    CheckedArrives p t (DerExit t.mem a.sp thread (flagWord flags) (DerFailure.classify sig)) := by
  have mem : (btcdRV64CheckSignatureEncodingBase, btcdRV64CheckSignatureEncoding) ∈ texts :=
    .head _
  have next := world.after place begun.step
  have code := (next.loaded _ mem).2
  have text := place.code _ mem
  have enabled : (t.regs 5 &&& 64 != 0) = true := by
    rw [begun.bits, (flagWord_bits flags).1, on]
  have run := signatureLength (n := sig.length - 1) (r := t.regs) code text enabled
    begun.slice.2 (by omega)
  rw [← begun.pc] at run
  obtain ⟨u, path, pc, sp, g, u5, _, u11, u12, _, umem⟩ := run
  have done (failure : Option DerFailure)
      (at_ : u.pc = btcdRV64CheckSignatureEncodingBase + derOffset failure) :
      DerExit t.mem a.sp thread (flagWord flags) failure u :=
    ⟨at_, sp.trans begun.stack, g.trans begun.thread, u5.trans begun.bits, umem⟩
  unfold DerFailure.classify
  by_cases short : sig.length - 1 < 8
  · rw [ite_eq_left short] at pc ⊢
    exact ⟨u, path, done _ pc⟩
  rw [ite_eq_right short] at pc ⊢
  by_cases long : 72 < sig.length - 1
  · rw [ite_eq_left long] at pc ⊢
    exact ⟨u, path, done _ pc⟩
  rw [ite_eq_right long] at pc ⊢
  have later := bytes.after begun.step
  have input : DerInput p u.mem (u.regs 11) sig := by
    intro j hj
    rw [u11, begun.slice.1, umem]
    have inside : j < sig.length := by omega
    refine ⟨⟨Nat.mod_one _, ?_⟩, ?_⟩
    · exact (later.1.mono fun _ h => h.read).field j 1 (by omega)
    rw [readByte, later.2 j inside, DerFailure.value, List.getD_eq_getElem _ _ inside]
    apply BitVec.eq_of_toNat_eq
    have small := (sig[j]).toBitVec.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, word, BitVec.toNat_ofNat]
    rfl
  have run := checkDerBody (r := u.regs) (by rw [umem]; exact code) text input (by omega) (by omega)
    (u12.trans begun.slice.2)
  rw [← pc] at run
  obtain ⟨v, more, vpc, vsp, vg, v5, vmem⟩ := run
  exact ⟨v, path.trans more, vpc, vsp.trans (sp.trans begun.stack),
    vg.trans (g.trans begun.thread), v5.trans (u5.trans begun.bits), vmem.trans umem⟩

/-- From the DER rule that fails to the return of its script error. -/
private theorem Begun.reject {failure : DerFailure}
    (begun : Begun H a thread vm back ptr flags (sig.length - 1)
      btcdRV64CheckSignatureEncodingBase m t) (world : World p H a thread vm flags m)
    (place : Place p H a thread vm) (top : 72 ≤ a.top) (even : back &&& ~~~1 = back)
    (stop : DerExit t.mem a.sp thread (flagWord flags) (some failure) s)
    (room : H.charge 24 ≤ H.room m) (boxes : Boxes p lib H) :
    Served p lib (Checked p H a thread back (some failure) (H.charge 24) m) s := by
  have held := place.held
  have main : (btcdRV64CheckSignatureEncodingBase, btcdRV64CheckSignatureEncoding) ∈ texts :=
    .head _
  have hop : (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline) ∈ texts :=
    .tail _ (.tail _ (.head _))
  have conv : (btcdRV64ConvTBase, btcdRV64ConvT) ∈ texts := .tail _ (.tail _ (.tail _ (.head _)))
  have type : (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType) ∈ data := .head _
  obtain ⟨pc, sp, g, _, smem⟩ := stop
  have next := world.after place begun.step
  have write : Span p.writable a.sp 48 := by
    simpa [word] using held.high (off := 0) (n := 48) held.write (by omega)
  have read : Span p.readable a.sp 48 := by
    simpa [word] using held.high (off := 0) (n := 48) held.read (by omega)
  have run := derBox (r := s.regs) (m := t.mem) failure (next.loaded _ main).2 (place.code _ main)
    (Deletion.codeApart write (place.code _ main).2) (next.loaded _ hop).2 (place.code _ hop)
    (Deletion.codeApart write (place.code _ hop).2) write place.aligned.1 sp
  rw [← pc, ← smem] at run
  refine Served.block run fun u ⟨upc, ulink, usp, ug, u10, u11, umem⟩ => ?_
  have writes : Changes [(a.sp + 24, 24)] t.mem u.mem := by
    rw [umem, smem]
    have low (off : Nat) (fits : off + 8 ≤ 24) (m : Memory) (v : Word) :
        Changes [(a.sp + 24, 24)] m (storeLE 8 m (a.sp + 24 + BitVec.ofNat 64 off) v) :=
      .store (.head _) fits rfl m v
    simpa only [DerFailure.localError, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] using ((low 0 (by decide) t.mem _).trans (low 8 (by decide) _ _)).trans
        (low 16 (by decide) _ _)
  have first : a.Step H 0 t.mem u.mem := .stack held fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact held.off_high (off := 24) (n := 24) off (by omega)
  have still (i : Nat) (hi : i < 72) (off : i < 24 ∨ 48 ≤ i) :
      u.mem (a.sp + word i) = t.mem (a.sp + word i) := writes _ fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  have here := next.after place first
  have fields := DerFailure.localError_fields s.mem a.sp failure.message.1 failure
  rw [← umem] at fields
  have ask : BoxCall p u := {
    pc := upc
    loaded := (here.loaded _ conv).2
    even := by rw [ulink]; cases failure <;> decide
    type := ⟨u10.trans (by decide +kernel), (here.data _ type).2⟩
    read := (here.data _ type).1.mono fun _ h => h.read
    value := by
      rw [u11]
      have lined := place.aligned.1
      have high := read.1
      refine ⟨?_, read.field 24 24 (by decide)⟩
      rw [BitVec.toNat_add]
      simp only [BitVec.reduceToNat]
      omega }
  refine boxes.enter ask (by have := begun.step.grown.room; have := first.grown.room; omega)
    fun v vpc reply => ?_
  have second : a.Step H (H.charge 24) u.mem v.mem :=
    ⟨reply.grown, fun x safe off => reply.kept x (by rw [usp]; exact safe) (by
      rw [usp]
      exact held.off_high (off := 8) (n := 16) off (by omega))⟩
  have quiet (i : Nat) (hi : i < 72) (off : i < 8 ∨ 48 ≤ i) :
      v.mem (a.sp + word i) = u.mem (a.sp + word i) :=
    reply.kept _ (by rw [usp]; exact here.used.area.2 i (by omega)) (by
      rw [usp]
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
      omega)
  have last := here.after place second
  have saved : readLE v.mem a.sp 8 = back := by
    have eq := read_copied (dst := a.sp) (src := a.sp) (off := 0) (n := 8) (m := t.mem)
      (heap := v.mem) (fun i hi => (quiet i (by omega) (.inl hi)).trans
        (still i (by omega) (.inl (by omega)))) (Nat.le_refl 8)
    simpa [word] using eq.trans (by simpa [word] using begun.link)
  have ret := derReject (r := v.regs) failure (last.loaded _ main).2 (place.code _ main)
    (reply.stack.trans usp) saved even
    ⟨place.aligned.1, by simpa [word] using read.field 0 8 (by decide)⟩
  rw [← show v.pc = _ from vpc.trans ulink] at ret
  obtain ⟨_, w, path, _, jump, wpc, wsp, wg, wmem, w10, w11⟩ := ret
  refine .code (path.tail jump) (.done ?_)
  exact {
    pc := wpc
    stack := wsp
    thread := wg.trans (reply.thread.trans (ug.trans g))
    outcome := by
      rw [w11, wmem]
      have early := (begun.step.trans first).grown
      refine ⟨w10, reply.read.1, ⟨reply.read.2.1, fun i hi => ⟨reply.read.2.2 i hi,
        fun used => reply.fresh i hi (early.live _ used), reply.live i hi⟩⟩, ?_⟩
      have copied := reply.copied
      rw [u11] at copied
      have at_ (off : Nat) (fits : off + 8 ≤ 24) := read_copied (off := off) (n := 8) copied fits
      refine ⟨?_, (at_ 8 (by decide)).trans fields.2.1, (at_ 16 (by decide)).trans fields.2.2⟩
      simpa [word] using (at_ 0 (by decide)).trans (by simpa [word] using fields.1)
    step := by
      rw [wmem]
      simpa using (begun.step.trans first).trans second
    link := fun i hi => by
      rw [wmem]
      exact ((quiet _ (by omega) (.inr (by omega))).trans
        (still _ (by omega) (.inr (by omega)))).trans (begun.caller i hi) }

/-- Every run of the signature check returns nil or the script error of the
first broken DER rule. -/
theorem signatureEncoding_run
    (asked : Asked btcdRV64CheckSignatureEncodingBase a thread vm back ptr (sig.length - 1) s)
    (world : World p H a thread vm flags s.mem) (place : Place p H a thread vm)
    (bytes : Bytes p H a s.mem ptr sig) (top : 72 ≤ a.top) (limit : sig.length ≤ 520)
    (room : H.charge 24 ≤ H.room s.mem) (boxes : Boxes p lib H) :
    Served p lib (Checked p H a thread back (fault flags sig) (H.charge 24) s.mem) s := by
  have main : (btcdRV64CheckSignatureEncodingBase, btcdRV64CheckSignatureEncoding) ∈ texts :=
    .head _
  refine Served.block (asked.begin (.inl ⟨rfl, rfl⟩) main world place top) fun t begun => ?_
  have next := world.after place begun.step
  have read : Span p.readable a.sp 8 := by
    simpa [word] using place.held.high (off := 0) (n := 8) place.held.read (by omega)
  obtain ⟨der, lowS, strict, _⟩ := flagWord_bits flags
  have finish {u : State} (g : u.regs 27 = thread)
      (ret : RunToRet (some p) u (PolicyBack t.mem a.sp back (u.regs 27))) :
      Served p lib (Checked p H a thread back none (H.charge 24) s.mem) u := by
    obtain ⟨_, v, path, _, jump, pc, sp, vg, vmem, tag, value⟩ := ret
    refine .code (path.tail jump) (.done ?_)
    exact {
      pc := pc
      stack := sp
      thread := vg.trans g
      outcome := ⟨tag, value⟩
      step := by
        have taken := begun.step.grown.room
        rw [vmem]
        exact ⟨⟨begun.step.grown.live, by omega⟩, begun.step.kept⟩
      link := by rw [vmem]; exact begun.caller }
  by_cases on : flags.derSig = true
  · rw [fault, ite_eq_left on]
    refine Served.block (begun.classify world place bytes on limit) fun u stop => ?_
    cases kind : DerFailure.classify sig with
    | some failure =>
      rw [kind] at stop
      exact begun.reject world place top asked.even stop room boxes
    | none =>
      rw [kind] at stop
      obtain ⟨pc, sp, g, bits, umem⟩ := stop
      have ret := derReturn (r := u.regs) (m := u.mem) (ra := back)
        (by rw [umem]; exact (next.loaded _ main).2) (place.code _ main)
        (by rw [bits, lowS]; decide) sp (by rw [umem]; exact begun.link) asked.even
        ⟨place.aligned.1, read⟩
      rw [← show u.pc = btcdRV64CheckSignatureEncodingBase + 374 from pc] at ret
      exact finish g (umem ▸ ret)
  rw [fault, ite_eq_right on]
  have clear : flagWord flags &&& 64 = 0 := by
    have := der
    rw [Bool.eq_false_of_not_eq_true on, bne_eq_false_iff_eq] at this
    exact this
  have ret := signatureMasksWith (r := t.regs) (next.loaded _ main).2 (place.code _ main)
    begun.bits ⟨strict, fun _ => ⟨clear, lowS⟩, fun h => absurd h (by decide)⟩ begun.stack
    begun.link asked.even ⟨place.aligned.1, read⟩
  rw [← begun.pc] at ret
  exact finish begun.thread ret

/-- The first broken rule decides the encoding check of the Script
interpreter. -/
theorem fault_answer (ne : sig ≠ []) : Script.Interpreter.checkSignatureEncoding flags sig =
    if fault flags sig = none then .ok () else .error .sigDer := by
  have valid := DerFailure.classify_none_iff sig
  have filled : sig.isEmpty = false := by simpa using ne
  unfold Script.Interpreter.checkSignatureEncoding fault
  rw [Script.isValidSignatureEncoding_eq_der]
  cases flags.derSig <;> cases kind : Secp256k1.Der.isValidSignatureEncoding sig <;>
    simp_all

end BtcLean.Impl.ISA.RV64.SigParse
