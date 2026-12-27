import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.LoopCursor
import BtcLean.Impl.ISA.RV64.CheckNeeds
import BtcLean.Impl.ISA.RV64.MultisigReturn
import BtcLean.Impl.ISA.RV64.OpCheckSigServed

/-!
  # The facts of the script loop at the entry of btcd's RV64 opcodeCheckSig

  The proof of the opcode describes the memory after both operands have left the
  main stack. Only the depth of the stack differs from the memory at the entry.
  As for OP_CHECKMULTISIG, all bytes that the opcode may not change are inputs.

  Checked claims:
  * The facts of the loop give the premises of the opcode if the stack has two
    items.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSigLoop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Multisig (linked_now seen_input)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {j : Job} {v : Visit} {m : Memory} {lib : Library} {S V E : Service} {ctx : SpendContext}
  {index e fee d : Nat} {link : Word} {key sig : Item} {rest : List Item}

/-- The frame of the opcode with the stack below it. -/
abbrev frameArea (v : Visit) : StackArea := ⟨v.a.sp - word 1056, v.a.depth - 1056, 1104⟩

/-- The addresses of the call. -/
abbrev entryCall (j : Job) (v : Visit) (m : Memory) (link : Word) (index : Nat)
    (key sig : Item) : OpCheckSig.Call where
  thread := v.g
  back := link
  outer := readLE m v.a.sp 8
  vm := j.pl.vm
  slices := ⟨key.ptr, key.cap, sig.ptr, sig.cap⟩
  cur := cursor j v
  index := index
  witness := decide (j.ctx.sigVersion = .witnessV0)
  rows := j.pl.rows

/-- The memory with `d` items on the main stack. -/
abbrev lowered (j : Job) (m : Memory) (d : Nat) : Memory :=
  storeLE 8 m (j.pl.vm + 296) (word d)

/-- The new depth is the only change. -/
theorem lowered_changes : Changes [(j.pl.vm + 296, 8)] m (lowered j m d) :=
  .store (off := 0) (width := 8) (.head _) (by decide) (by simp) _ _

/-- The kept bytes have their values. -/
theorem lowered_same : ∀ x, kept j v m x → lowered j m d x = m x := fun x mem =>
  lowered_changes x fun r one => mem.2.2 r (by
    obtain rfl := List.mem_singleton.mp one
    exact .head _)

/-- The runtime does not see the store. -/
theorem lowered_grown (given : Given j v m) : j.H.Grown 0 m (lowered j m d) := by
  refine .plain fun x mine => lowered_changes x fun r one => ?_
  obtain rfl := List.mem_singleton.mp one
  by_contra! inside
  have own := given.holds.owned (j.pl.vm + 296, 8) (List.mem_of_getElem? (i := 1) rfl)
  have bad := (own.safe.2 _ inside).user
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact bad mine

/-- The frame of the opcode is free, and the kept bytes are inputs. -/
theorem visit_frame (given : Given j v m) (deep : 1056 ≤ v.a.depth) :
    GoFrame j.p j.H (frameArea v) v.g (kept j v m) (lowered j m d) (lowered j m d) := by
  have top := given.area.2
  have fr := (spared_frame given.frame (input_out given)).callee (k := 1056)
    (d := v.a.depth - 1056) (top := 1104) (by omega) (by omega) rfl
  have grown := lowered_grown (d := d) given
  exact GoFrame.rebase (start := m) { fr with
    used := ⟨⟨fr.used.area.1, fun i hi => (fr.used.area.2 i hi).grown grown⟩,
      fun x low high => grown.live x (fr.used.whole x low high)⟩
    same := lowered_same
    safe := fun x mem => (fr.safe x mem).grown grown }

/-- An input of the loop has the same value and is an input of the call. -/
theorem visit_given (given : Given j v m)
    (known : CheckGiven j.p S V E ctx j.pl.vm index v.I m) :
    CheckGiven j.p S V E ctx j.pl.vm index (kept j v m) (lowered j m d) :=
  known.steady fun x mem => ⟨input_kept given x mem, lowered_same x (input_kept given x mem)⟩

/-- The limits of the call. -/
theorem visit_limits (given : Given j v m) (needs : CheckNeeds j lib S V E ctx index e fee)
    (even : link &&& ~~~1 = link) (first : key.At j.p v.I m) (second : sig.At j.p v.I m) :
    OpCheckSig.Frame j.p j.H S V E (frameArea v) (entryCall j v m link index key sig)
      j.ctx.script sig.bytes key.bytes := by
  have known := needs.known _ _ given.extra
  have deep := needs.deep
  have area := given.area.1
  have fr := visit_frame (d := 0) given (by omega)
  exact {
    place := {
      aligned := ⟨fr.aligned, fr.guard.1, given.holds.engine.lined.1⟩
      held := fr.held
      code := fun t mem => (known.texts t (List.mem_append_left _ (by
        simp only [Multisig.texts, List.mem_append]
        exact .inl (.inr mem)))).1 }
    code := fun t mem => (known.texts t (List.mem_append_right _ mem)).1
    even := even
    deep := by dsimp only; omega
    hash := needs.hash
    top := le_rfl
    fits := cursor_fits given needs.list
    small := given.holds.engine.size.2.2
    limit := ⟨second.2.2.1, first.2.2.1⟩
    caps := ⟨second.2.2.2, first.2.2.2⟩ }

/-- The fields of the engine that select the verifier. -/
theorem visit_mode (given : Given j v m) (needs : CheckNeeds j lib S V E ctx index e fee)
    (bare : ¬Bare v.op) :
    Execute.Route (decide (j.ctx.sigVersion = .witnessV0)) j.pl.vm m ∧
      readLE m (j.pl.vm + 424) 8 = 0 := by
  have mode := given.mode
  have tap := given.holds.engine.tap
  have ecdsa := needs.ecdsa
  cases kind : j.ctx.sigVersion with
  | base =>
    rw [kind] at mode
    exact ⟨mode.2.resolve_right bare, tap.trans mode.1⟩
  | witnessV0 =>
    rw [kind] at mode
    exact ⟨⟨mode.2.1, mode.2.2, (needs.segwit kind _ _ given.extra).present⟩, tap.trans mode.1⟩
  | tapscript => exact absurd kind ecdsa

/-- The memory facts of the call. -/
theorem visit_env (given : Given j v m) (needs : CheckNeeds j lib S V E ctx index e fee)
    (bare : ¬Bare v.op) (first : key.At j.p v.I m) (second : sig.At j.p v.I m) :
    OpCheckSig.Env j.p j.H S V E (frameArea v) (entryCall j v m link index key sig) j.ctx.flags
      j.ctx.script sig.bytes key.bytes (lowered j m d) := by
  have deep := needs.deep
  have area := given.area.1
  have fr := visit_frame (d := d) given (by omega)
  have known := visit_given (d := d) given (needs.known _ _ given.extra)
  have engine := given.holds.engine
  have input {b : Word} {n : Nat} (s : Span (Seen j.p (kept j v m)) b n) := seen_input fr s
  have vm {off n : Nat} (fits : off + n ≤ 440)
      (apart : off + n ≤ 296 ∨ 304 ≤ off ∧ off + n ≤ 376 ∨ 384 ≤ off) :=
    given.holds.engine_spared (off := off) (n := n) given.frame fits apart
  have read {off n : Nat} (fits : off + n ≤ 440)
      (apart : off + n ≤ 296 ∨ 304 ≤ off ∧ off + n ≤ 376 ∨ 384 ≤ off) :
      readLE (lowered j m d) (j.pl.vm + word off) n = readLE m (j.pl.vm + word off) n :=
    Spend.TxRead.Spans.keep lowered_same (vm fits apart)
  have each : ∀ x, Seen j.p (kept j v m) x → (frameArea v).Input j.p j.H (lowered j m d) x :=
    fun x s => ⟨s.1, fr.off x s.2, fr.safe x s.2⟩
  have wide : ∀ x, Seen j.p v.I x → Seen j.p (kept j v m) x := fun x s =>
    ⟨s.1, input_kept given x s.2⟩
  have item {x : Item} (at_ : x.At j.p v.I m) :
      SigParse.Bytes j.p j.H (frameArea v) (lowered j m d) x.ptr x.bytes :=
    ⟨input (at_.1.mono wide), fun i hi =>
      (lowered_same _ (wide _ (at_.1.2 i hi)).2).trans (at_.2.1 i hi)⟩
  have field {off n : Nat} (fits : off + n ≤ 440)
      (apart : off + n ≤ 296 ∨ 304 ≤ off ∧ off + n ≤ 376 ∨ 384 ≤ off) :
      Span ((frameArea v).Input j.p j.H (lowered j m d)) (j.pl.vm + word off) n :=
    input ⟨(vm fits apart).1, fun i hi =>
      ⟨(engine.read.field off n fits).2 i hi, (vm fits apart).2 i hi⟩⟩
  have base (b : Word) : b + word 0 = b := BitVec.add_zero _
  have record : Span (Seen j.p (kept j v m)) (cursor j v).record 24 := by
    rw [record_at]
    exact engine.record.1.mono wide
  have row (off : Nat) (fits : off + 8 ≤ 24) :
      readLE (lowered j m d) ((cursor j v).record + word off) 8 =
        readLE m ((cursor j v).record + word off) 8 :=
    Spend.TxRead.Spans.keep lowered_same ((record.mono fun _ s => s.2).field off 8 fits)
  have loaded {t : Word × Array (BitVec 8)} (mem : t ∈ Multisig.texts ++ OpCheckSig.texts) :=
    linked_now fr (known.texts t mem)
  have constant {t : Word × Array (BitVec 8)} (mem : t ∈
      (btcdRV64ScriptErrorPointerTypeBase, btcdRV64ScriptErrorPointerType) :: Multisig.datas) :
      Span ((frameArea v).Input j.p j.H (lowered j m d)) t.1 t.2.size ∧
        Text.Mapped t.1 t.2 (lowered j m d) := by
    obtain ⟨readable, span, image⟩ := known.datas t mem
    exact ⟨input ⟨span.1, fun i hi => ⟨readable.2 i hi, span.2 i hi⟩⟩, image⟩
  exact {
    used := fr.used
    guard := input ⟨fr.guard.2.1.1, fun i hi => ⟨fr.guard.2.1.2 i hi, fr.guard.2.2.2 i hi⟩⟩
    bound := fr.bound
    mark := fr.mark
    barrier := ⟨input known.barrier.1, known.barrier.2⟩
    flags := by
      have one := field (off := 0) (n := 4) (by decide) (by decide)
      have two := read (off := 0) (n := 4) (by decide) (by decide)
      rw [base] at one two
      exact ⟨one, two.trans engine.flags⟩
    data := fun t mem => constant (.tail _ (List.mem_append_left _ (List.mem_append_right _ mem)))
    loaded := fun t mem => loaded (List.mem_append_left _ (by
      simp only [Multisig.texts, List.mem_append]
      exact .inl (.inr mem)))
    image := fun x mem => ⟨each x (known.images V (by simp) x mem).1,
      (known.images V (by simp) x mem).2⟩
    keyAt := item first
    sigAt := item second
    cursor := {
      fields := field (off := 128) (n := 48) (by decide) (by decide)
      scripts := ⟨(read (off := 128) (n := 8) (by decide) (by decide)).trans engine.scripts.1,
        (read (off := 136) (n := 8) (by decide) (by decide)).trans engine.scripts.2⟩
      place := ⟨(read (off := 152) (n := 8) (by decide) (by decide)).trans engine.index.1,
        (read (off := 168) (n := 8) (by decide) (by decide)).trans given.holds.separator.1⟩
      span := input record
      slice := by
        have one := row 0 (by decide)
        have two := row 8 (by decide)
        have three := row 16 (by decide)
        obtain ⟨ptr, len, cap⟩ := engine.record.2
        rw [← record_at (v := v)] at ptr len cap
        rw [base] at one
        exact ⟨one.trans ((congrArg (readLE m · 8) (base _).symm).trans ptr), two.trans len,
          three.trans cap⟩
      bytes := ⟨input (engine.code.1.mono wide), fun i hi =>
        (lowered_same _ (wide _ (engine.code.1.2 i hi)).2).trans (engine.code.2 i hi)⟩ }
    engine := by
      have grown := lowered_grown (d := d) given
      refine ⟨engine.read.1, fun i hi => ⟨engine.read.2 i hi, ?_, ?_⟩⟩
      · exact given.frame.held.off_callee (k := 1056) (d := v.a.depth - 1056) (n := 1104)
          ((given.holds.engine_off given.frame).2 i hi) (by omega)
          (by have := given.area.2; omega)
      exact (given.frame.held.safe ((given.holds.engine_safe given.frame).2 i hi)
        (by omega)).grown grown
    route := by
      have ⟨mode, tap⟩ := visit_mode given needs bare
      refine ⟨mode.kept fun off at_ => ?_,
        (read (off := 424) (n := 8) (by decide) (by decide)).trans tap⟩
      exact read (off := off) (n := 8) (by omega) (by omega)
    cache := known.cache.now each fun _ _ => rfl
    index := known.index.1
    tx := Legacy.spans_mono each known.tx
    lined := known.lined
    sized := known.sized
    slot := input known.slot
    records := input known.records
    hits := input known.hits
    tables := known.tables
    scalar := ⟨each _ known.scalar.1, known.scalar.2⟩
    types := fun t mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact constant (.head _)
      exact constant (.tail _ (List.mem_append_right _ mem))
    code := fun t mem => loaded (List.mem_append_right _ mem)
    images := ⟨fun x mem => ⟨each x (known.images S (by simp) x mem).1,
        (known.images S (by simp) x mem).2⟩,
      fun x mem => ⟨each x (known.images E (by simp) x mem).1,
        (known.images E (by simp) x mem).2⟩⟩ }

/-- The verifier for a witness program, its cached hashes and the amount. -/
theorem visit_witness (given : Given j v m) (needs : CheckNeeds j lib S V E ctx index e fee)
    (version : j.ctx.sigVersion = .witnessV0) :
    OpCheckSig.WitnessServices j.p lib j.H V ((frameArea v).Input j.p j.H (lowered j m d)) e fee
        (lowered j m d) ∧
      CachedHashes ((frameArea v).Input j.p j.H (lowered j m d)) (lowered j m d)
        (readLE (lowered j m d) (j.pl.vm + 96) 8) ctx.tx.body ∧
      UInt64.ofBitVec (readLE (lowered j m d) (j.pl.vm + 416) 8) = ctx.amount := by
  have deep := needs.deep
  have area := given.area.1
  have fr := visit_frame (d := d) given (by omega)
  have extra := j.steady _ (kept j v m) _ (lowered j m d) given.extra fun x mem =>
    ⟨input_kept given x mem, lowered_same x (input_kept given x mem)⟩
  have segwit := needs.segwit version _ _ extra
  have each : ∀ x, Seen j.p (kept j v m) x → (frameArea v).Input j.p j.H (lowered j m d) x :=
    fun x s => ⟨s.1, fr.off x s.2, fr.safe x s.2⟩
  exact ⟨(needs.serves version _ _ extra).now each fun _ _ => rfl,
    segwit.hashes.now each fun _ _ => rfl, segwit.amount⟩

/-- The two operands on the main stack at the entry. -/
theorem visit_operands (given : Given j v m) (needs : CheckNeeds j lib S V E ctx index e fee)
    {r : Nat → Word} (stack : r 2 = v.a.sp) (thread : r 27 = v.g) (self : r 14 = j.pl.vm)
    (loaded : Handler.Items (Handler.ground j v m) (key :: sig :: rest) m)
    (few : (key :: sig :: rest).length ≤ j.pl.rows) :
    OpCheckSig.Operands j.p (v.a.sp - word 1056 - word 136) j.pl.main
      (entryCall j v m (r 1) index key sig) key.bytes.length sig.bytes.length rest.length
      ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ := by
  have deep := needs.deep
  have area := given.area.1
  have fr := visit_frame (d := 0) given (by omega)
  have known := needs.known _ _ given.extra
  have engine := given.holds.engine
  have held := fr.held
  have low := held.deep
  have align := fr.aligned
  dsimp only at low align
  have floor := StackArea.below_nat (sp := v.a.sp - word 1056) (k := 136) (by omega)
  have top : v.a.sp - word 1056 - word 136 + 1192 = v.a.sp := by
    rw [BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have own (i : Nat) {r : Word × Nat}
      (eq : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some r) :=
    given.holds.owned r (List.mem_of_getElem? eq)
  have rows := own 5 (r := (j.pl.main, 24 * j.pl.rows)) rfl
  have depth := own 1 (r := (j.pl.vm + 296, 8)) rfl
  have clear {b : Word} {n : Nat} (off : Span (frameArea v).Off b n)
      (gap : DisjointRead (j.pl.vm + 296) 8 b n) :
      Clear [(v.a.sp - word 1056 - word 136, 1240), (j.pl.vm + 296, 8)] b n := by
    intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact held.apart_low off (by dsimp only; omega) (by dsimp only; omega)
    exact gap
  have small : rest.length + 2 ≤ j.pl.rows := few
  have wide := engine.short
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈
      Multisig.texts ++ OpCheckSig.texts := List.mem_append_right _ (.head _)
  have pop : (btcdRV64NipNBase, btcdRV64NipN) ∈ Multisig.texts ++ OpCheckSig.texts :=
    List.mem_append_left _ (by simp [Multisig.texts])
  exact {
    pc := rfl
    regs := ⟨rfl, stack.trans top.symm, thread, self⟩
    outer := by rw [top]
    code := ⟨⟨(known.texts _ opcode).2.2, (known.texts _ opcode).1⟩,
      (known.texts _ pop).2.2, (known.texts _ pop).1⟩
    frame := ⟨by rw [floor]; omega, held.low held.write (by dsimp only; omega)
      (by dsimp only; omega), held.low held.read (by dsimp only; omega) (by dsimp only; omega)⟩
    guard := ⟨⟨fr.guard.1, fr.guard.2.1⟩, clear (fr.guard.2.2.mono fr.off)
      (fun i hi => (fr.guard.2.2.2 i hi).2.2 _ (.head _)), by
        have bound := given.frame.bound
        rw [floor, StackArea.below_nat (by omega)]
        dsimp only
        omega⟩
    engine := ⟨engine.lined.1, engine.read, depth.write, held.apart_low
      ((given.holds.engine_off given.frame).mono fun x away =>
        given.frame.held.off_callee (k := 1056) (d := v.a.depth - 1056) (n := 1104) away
          (by omega) (by have := given.area.2; omega)) (by dsimp only; omega)
      (by dsimp only; omega)⟩
    bound := ⟨small, engine.short⟩
    header := ⟨(congrArg (readLE m · 8) (BitVec.add_zero _)).trans engine.main.1, by
      have := loaded.1
      rwa [show j.pl.vm + 288 + 8 = j.pl.vm + 296 by rw [BitVec.add_assoc]; rfl], by
      rw [show j.pl.vm + 288 + 16 = j.pl.vm + 304 by rw [BitVec.add_assoc]; rfl]
      exact engine.main.2⟩
    slices := ⟨loaded.2.2.1.row (front := []), loaded.2.2.1.row (front := [key])⟩
    slots := fun i lo hi => ⟨rows.read.field (24 * i) 24 (by dsimp only; omega), by
        have := engine.lined.2.1
        rw [StackPush.slot, BitVec.toNat_add, word, BitVec.toNat_ofNat]
        omega,
      clear (Span.mono (rows.off.field (24 * i) 24 (by dsimp only; omega)) fun x away =>
          given.frame.held.off_callee (k := 1056) (d := v.a.depth - 1056) (n := 1104) away
            (by omega) (by have := given.area.2; omega))
        ((given.stage.apart).field (24 * i) 24 (by change _ ≤ 24 * j.pl.rows; omega))⟩ }

end BtcLean.Impl.ISA.RV64.CheckSigLoop
