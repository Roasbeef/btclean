import BtcLean.Impl.ISA.LoopList
import BtcLean.Impl.ISA.LoopRedeem
import BtcLean.Impl.ISA.Spend.BodyMoved
import BtcLean.Impl.ISA.X86.EngineBase
import BtcLean.Impl.ISA.X86.EngineBuilt
import BtcLean.Impl.ISA.X86.EngineCovers
import BtcLean.Impl.ISA.X86.EngineRedeem

/-!
  # From NewEngine to btcd's script loop on x86-64

  Checked claims:
  * NewEngine returns an engine and a nil error for every P2SH input whose input
    script has only pushes, and for every spend without P2SH and without a
    witness program whose scripts parse.
  * When the caller then calls Execute, the memory holds the first state of the
    Script rule, so the script loop can start.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt roots withObject)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Segwit (puts puts_changes puts_new)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Arrival Called Covers Separate SpendGiven SpendInputs taken
  taken_covers)
open BtcLean.Script (SignatureChecker SpendContext isPayToScriptHash isPushOnly witnessProgram?)

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra vm pair main alt : Word}
  {i count : Nat} {sig pk : List UInt8} {flags : Script.Flags} {ctx : SpendContext} {s : State}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}

/-- The two scripts as NewEngine gets them. -/
def given (sig pk : List UInt8) (script cap : Word) (r : Nat → Word) : Scripts := fun k =>
  if k = 0 then (sig, script, cap.toNat) else (pk, r 0, (r 1).toNat)

/-- The start of the first script that is not empty. -/
def opening (a : StackArea) (r : Nat → Word) (vm pair : Word) (I : Word → Prop) (spare : Nat) :
    Turn := ⟨0, .initial [] 0, a, r 14, taken vm pair I, 0, 0, spare⟩

namespace EngineBase

private theorem word_nil {l : List UInt8} (small : l.length ≤ 10000) :
    word l.length = 0 ↔ l = [] := by
  constructor
  · intro eq
    have := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact List.length_eq_zero_iff.mp this
  · rintro rfl
    rfl

/-- The bits of the flags argument that NewEngine tests. The flags for a clean
stack, a push-only input script and minimal data are policy rules, and they are
off. -/
theorem bits (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx) :
    (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false ∧
      (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false ∧
      (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false ∧
      (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = flags.witness ∧
      (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = flags.p2sh := by
  rw [h.mask]
  generalize flags = f
  cases f
  decide +revert +kernel

/-- NewEngine returns a new engine. Under the witness rule there must be no
witness and no witness program, also not in the last push of a P2SH input, and
the calls for the redeem script need a deeper stack. -/
theorem returns
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx)
    (some' : sig ≠ [] ∨ pk ≠ [])
    (hash : (flags.p2sh && isPayToScriptHash pk) = true → isPushOnly sig = true ∧
      (flags.witness = true → witnessProgram? (FinalData.last sig).data = none ∧
        RedeemStack p live respond m r f old fs))
    (plain : flags.witness = true → witnessProgram? pk = none ∧ ctx.tx.inputWitness i = []) :
    ∃ vm pair main alt s, Built (flags.p2sh && isPayToScriptHash pk) p live respond old fs vm pair
      main alt r f m at_.script (word sig.length) at_.cap s := by
  obtain ⟨clean, push, minimal, active, p2sh⟩ := h.bits
  have room : (readLE m (r 14 + 16) 8).toNat < (old + 136).toNat := by
    have low := h.unlocking.access.layout.read.1
    have high := h.setup.read.1
    have guard := h.parser.room
    have eq := congrArg BitVec.toNat (child_top old)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child old).toNat + 232) % 2 ^ 64 = old.toNat at eq
    change _ < (old.toNat + 136) % 2 ^ 64
    omega
  have full : word sig.length ≠ 0 ∨ r 3 ≠ 0 := by
    rw [h.size]
    exact some'.imp (fun no eq => no ((word_nil h.short.1).mp eq))
      fun no eq => no ((word_nil h.short.2).mp eq)
  have apart (vm pair : Word) (t : State) (via : ViaPair p live respond old fs vm pair r f m t) :
      ClearAt true old vm 440 ∧ ClearAt true old pair 48 := by
    obtain ⟨u, one, -⟩ := id via
    exact ⟨h.engine vm u one, h.array vm pair t via⟩
  cases both : flags.p2sh && isPayToScriptHash pk with
  | true =>
    obtain ⟨pushes, nested⟩ := hash both
    obtain ⟨on, lock⟩ := Bool.and_eq_true_iff.mp both
    cases wit : flags.witness with
    | false =>
      obtain ⟨vm, pair, main, alt, s, ret⟩ := returns_hash h.setup at_ clean push (p2sh.trans on)
        h.top h.zero.1 h.zero.2 h.objects h.engine h.array h.free h.parser h.scanner
        h.unlocking h.locking h.size lock h.short.1 pushes h.stack h.allocations minimal
        (active.trans wit) h.source h.link.1
      exact ⟨vm, pair, main, alt, s, ret.built⟩
    | true =>
      obtain ⟨-, observed, code⟩ := h.witness wit
      obtain ⟨absent, deep⟩ := nested wit
      rw [(plain wit).2] at observed
      exact returns_redeem h.setup at_ observed clean push minimal (active.trans wit)
        (p2sh.trans on) h.top h.zero.1 h.zero.2 h.link.1 h.objects h.engine h.array h.free deep
        h.parser h.scanner h.unlocking h.locking h.size lock h.short.1 pushes
        (scriptHash_plain lock) absent h.stack h.allocations code h.source
  | false =>
    have other : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = false ∨
        isPayToScriptHash pk = false := (Bool.and_eq_false_iff.mp both).imp_left p2sh.trans
    cases wit : flags.witness with
    | false =>
      obtain ⟨vm, pair, main, alt, s, ret⟩ := returns_unlessHash h.setup at_ full clean push other
        h.top h.zero.1 h.zero.2 h.unlocking.access.guard room h.objects apart h.free h.parser
        h.unlocking h.locking h.size h.short.1 h.short.2 h.stack h.allocations minimal
        (active.trans wit) h.source h.link.1
      exact ⟨vm, pair, main, alt, s, ret.built⟩
    | true =>
      obtain ⟨on, observed, code⟩ := h.witness wit
      rw [(plain wit).2] at observed
      obtain ⟨vm, pair, main, alt, s, ret⟩ := returns_witnessAbsent h.setup at_ observed full clean
        push minimal (active.trans wit) (p2sh.trans on)
        (other.resolve_left fun off => absurd ((p2sh.trans on).symm.trans off) (by decide))
        (plain wit).1
        h.top h.zero.1 h.zero.2 h.link.1
        h.objects apart h.free h.parser h.unlocking h.locking h.size h.short.1 h.short.2 h.stack
        h.allocations code.build code.test h.source
      exact ⟨vm, pair, main, alt, s, ret.built⟩

variable (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx)
  {hash : Bool} {g : Option ProgramWords} {o : Word × Word}
include h

/-- The inputs keep their values during NewEngine. -/
theorem same (ret : BuiltWith hash p live old fs vm pair main alt r m at_.script
    (word sig.length) at_.cap s g o) (x : Word) (mem : I x) : s.mem x = m x := by
  obtain ⟨alive, away⟩ := h.inputs x mem
  have one : ∀ j, j < 1 → x + BitVec.ofNat 64 j = x := fun j lt => by
    obtain rfl : j = 0 := by omega
    exact BitVec.add_zero x
  have read := ret.data.kept x 1 ⟨by have := x.isLt; omega, fun j lt => (one j lt).symm ▸ alive⟩
    fun j lt => (one j lt).symm ▸ away
  have read : (s.mem x).setWidth 64 = (m x).setWidth 64 := by simpa [readLE] using read
  simpa using congrArg (BitVec.setWidth 8) read

omit h in
/-- The four objects do not overlap. -/
theorem separate (ret : BuiltWith hash p live old fs vm pair main alt r m at_.script
    (word sig.length) at_.cap s g o) : Separate vm pair main alt := by
  have data := ret.data
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, items, others, -⟩ := ret
  have one : Span (roots live vm pair) vm 440 := data.engine.protectedSpan.mono fun _ => .inl
  have two : Span (roots live vm pair) pair 48 := data.array.protectedSpan
  have three : Span (withObject (roots live vm pair) main (24 * 1003)) main (24 * 1003) :=
    items.protectedSpan
  simp only [Separate, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    or_false, forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
  exact ⟨⟨(Apart.of_reads (data.array.apart data.engine.protectedSpan)).symm,
      (Apart.of_reads (items.apart one)).symm,
      (Apart.of_reads (others.apart (one.mono fun _ => .inl))).symm⟩,
    ⟨(Apart.of_reads (items.apart two)).symm,
      (Apart.of_reads (others.apart (two.mono fun _ => .inl))).symm⟩,
    (Apart.of_reads (others.apart three)).symm⟩

/-- The list of the engine holds both scripts. The inputs `K` of Execute are any that cover it. -/
theorem listed_in {K : Word → Prop} (ret : BuiltWith hash p live old fs vm pair main alt r m
      at_.script (word sig.length) at_.cap s g o)
    (arrival : Arrival p H a (r 14) J vm pair main alt s.mem)
    (cover : Covers vm pair I K) (k : Nat) (lt : k < 2) :
    ScriptAt p K s.mem pair k (given sig pk at_.script at_.cap r k).2.1
      (given sig pk at_.script at_.cap r k).2.2 (given sig pk at_.script at_.cap r k).1 := by
  have data := ret.data
  have text {b cap : Word} {bytes : List UInt8}
      (source : ParseInput p live m old (r 14) b cap bytes)
      (span : Span I b bytes.length) : Span (Seen p K) b bytes.length ∧
        ∀ j (hj : j < bytes.length), s.mem (b + word j) = bytes[j].toBitVec :=
    ⟨⟨span.1, fun j hj => ⟨((source.access.lookup j hj).2.2.1.2 j hj).2,
        cover.old _ (span.2 j hj)⟩⟩,
      fun j hj => (h.same ret _ (span.2 j hj)).trans (source.contents j hj)⟩
  have record (off : Nat) (fits : off + 24 ≤ 48) :
      Span (Seen p K) (pair + word off) 24 :=
    ⟨(arrival.list.read.field off 24 fits).1, fun j hj =>
      ⟨(arrival.list.read.field off 24 fits).2 j hj, cover.list _ (by
        have := hits_offset (a := pair) (n := 48) (i := off + j) (by omega)
        rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this)⟩⟩
  have lined : pair.toNat % 8 = 0 := data.array.2.2.1
  have whole (v : Word) : word v.toNat = v := by rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have cases' : k = 0 ∨ k = 1 := by omega
  rcases cases' with rfl | rfl
  · refine ⟨lined, ⟨record 0 (by decide), ?_⟩, ⟨h.unlocking.fits, h.unlocking.limit, ?_⟩,
      text h.unlocking h.scripts.1⟩
    · change SliceAt s.mem (pair + word 0) at_.script (word sig.length) (word at_.cap.toNat)
      rw [whole, show pair + word 0 = pair from BitVec.add_zero pair]
      exact data.unlocking
    · change sig.length < _
      have := h.short.1
      omega
  · refine ⟨lined, ⟨record 24 (by decide), ?_⟩, ⟨h.locking.fits, h.locking.limit, ?_⟩,
      text h.locking h.scripts.2⟩
    · change SliceAt s.mem (pair + 24) (r 0) (word pk.length) (word (r 1).toNat)
      rw [whole, ← h.size]
      exact data.locking
    · change pk.length < _
      have := h.short.2
      omega

/-- The list of the engine holds both scripts. -/
theorem listed (ret : BuiltWith hash p live old fs vm pair main alt r m at_.script
    (word sig.length) at_.cap s g o) (arrival : Arrival p H a (r 14) J vm pair main alt s.mem)
    (wide : ∀ x, I x → J x) (k : Nat) (lt : k < 2) :
    ScriptAt p (taken vm pair J) s.mem pair k (given sig pk at_.script at_.cap r k).2.1
      (given sig pk at_.script at_.cap r k).2.2 (given sig pk at_.script at_.cap r k).1 :=
  h.listed_in ret arrival (taken_covers wide) k lt

/-- The engine holds the transaction. The inputs `K` of Execute are any that cover it. -/
theorem spending_in {K : Word → Prop} (ret : BuiltWith hash p live old fs vm pair main alt r m
      at_.script (word sig.length) at_.cap s g o)
    (arrival : Arrival p H a (r 14) J vm pair main alt s.mem) (cover : Covers vm pair I K) :
    SpendGiven p ctx vm K s.mem (bif hash then 1 else 0) := by
  obtain ⟨-, index, cache, tx⟩ := ret.arguments
  have byte (x : Word) (seen : Seen p I x) : s.mem x = m x := h.same ret x seen.2
  have moved : Spend.TxRead.SameHeader s.mem (r 7) (vm + 8) := fun k => by
    have lt := k.isLt
    refine Eq.trans ?_ (Spend.TxRead.Spans.keep byte
      (h.spans.header.field (8 * k.val) 8 (by omega))).symm
    refine Eq.trans ?_ (tx k)
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have fixed (off n : Nat) (fits : off + n ≤ 128) :
      Span (Seen p K) (vm + word off) n :=
    ⟨(arrival.engine.read.field off n (by omega)).1, fun j hj =>
      ⟨(arrival.engine.read.field off n (by omega)).2 j hj, cover.first _ (by
        have := hits_offset (a := vm) (n := 128) (i := off + j) (by omega)
        rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this)⟩⟩
  have wider : ∀ x, Seen p I x → Seen p K x := fun _ s => ⟨s.1, cover.old _ s.2⟩
  have spans := h.spans.kept byte
  have body := moved.body.trans (h.spans.body byte)
  have even : (vm + 8).toNat % 8 = 0 := by
    have : vm.toNat % 8 = 0 := ret.data.engine.2.2.1
    rw [BitVec.toNat_add]
    change (vm.toNat + 8) % _ % 8 = 0
    omega
  refine {
    tx := moved.spans (RV64.Legacy.spans_mono wider spans) (fixed 8 64 (by decide))
    lined := moved.aligned (RV64.Legacy.aligned_after byte h.spans h.lined) even
    sized := moved.sized (h.sized.kept byte h.spans)
    body := h.body.1.trans body.symm
    own := fixed 72 24 (by decide)
    index := ⟨index.trans (at_.index.trans (by rw [h.body.2])), ?_⟩
    version := ret.zeros.1
    mark := ret.marker
    cache := cache.trans h.nocache }
  have count' : Spend.TxRead.count s.mem (vm + 16) = count := by
    have one : readLE s.mem (vm + 8 + 16) 8 = readLE s.mem (r 7 + 16) 8 := moved 2
    have two : readLE s.mem (r 7 + 16) 8 = readLE m (r 7 + 16) 8 :=
      Spend.TxRead.Spans.keep byte (h.spans.header.field 16 8 (by decide))
    have fits := at_.fits
    rw [Spend.TxRead.count, show vm + 16 + 8 = vm + 8 + 16 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl, one, two, at_.size.2.2, word,
      BitVec.toNat_ofNat]
    omega
  rw [count', ← h.body.2]
  exact at_.valid

/-- The engine holds the transaction. -/
theorem spending (ret : BuiltWith hash p live old fs vm pair main alt r m at_.script
    (word sig.length) at_.cap s g o) (arrival : Arrival p H a (r 14) J vm pair main alt s.mem)
    (wide : ∀ x, I x → J x) :
    SpendGiven p ctx vm (taken vm pair J) s.mem (bif hash then 1 else 0) :=
  h.spending_in ret arrival (taken_covers wide)

/-- The engine is at the start of the first script that is not empty. -/
private theorem engine_ready (ret : BuiltWith hash p live old fs vm pair main alt r m
      at_.script (word sig.length) at_.cap s g o)
    (arrival : Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (checker : SignatureChecker)
    {k : Nat} (first : k = if sig = [] then 1 else 0) :
    Engine p (taken vm pair J)
      ⟨flags, .base, checker, (given sig pk at_.script at_.cap r k).1⟩
      ⟨vm, main, alt, pair, 2, k, (given sig pk at_.script at_.cap r k).2.1,
        (given sig pk at_.script at_.cap r k).2.2, 0, 1003⟩ s.mem := by
  have lt : k < 2 := by split at first <;> omega
  have entry := h.listed ret arrival wide k lt
  obtain ⟨flag, -⟩ := ret.arguments
  obtain ⟨-, -, lax, lax', -, -, -, -, tap, -⟩ := ret.zeros
  obtain ⟨list, index, one, two⟩ := ret.headers
  have move (o x c : Word) (n : Nat) (eq : o + x = c) :
      readLE s.mem (vm + o + x) n = readLE s.mem (vm + c) n := by rw [BitVec.add_assoc, eq]
  have number : (if word sig.length = 0 then (1 : Word) else 0) = word k := by
    rw [first]
    by_cases nil : sig = []
    · rw [ite_eq_left ((word_nil h.short.1).mpr nil), ite_eq_left nil]
      rfl
    · rw [ite_eq_right (fun eq => nil ((word_nil h.short.1).mp eq)), ite_eq_right nil]
      rfl
  have start (o : Word) {v : Word} (eq : readLE s.mem (vm + o + 0) 8 = v) :
      readLE s.mem (vm + o) 8 = v := (congrArg (readLE s.mem · 8) (BitVec.add_zero _)).symm.trans eq
  have wide₁ : readLE s.mem (vm + 304) 8 = word 1003 :=
    (move 288 16 304 8 (by decide)).symm.trans one.2.2
  have wide₂ : readLE s.mem (vm + 336) 8 = word 1000 :=
    (move 320 16 336 8 (by decide)).symm.trans two.2.2
  have both : readLE s.mem (vm + 136) 8 = word 2 :=
    (move 128 8 136 8 (by decide)).symm.trans list.2.1
  have flagged : readLE s.mem vm 4 = Spend.flagWord flags := by
    rw [flag, h.mask]
    rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, items, others, data⟩ := ret
  exact {
    lined := ⟨data.engine.2.2.1, items.2.2.1, others.2.2.1⟩
    read := arrival.engine.read
    write := arrival.engine.write
    fixed := arrival.fixed
    flags := flagged
    main := ⟨start 288 one.1, wide₁⟩
    alt := ⟨start 320 two.1, wide₂⟩
    wide := ⟨le_rfl, by dsimp only; decide⟩
    lax := ⟨lax, lax'⟩
    scripts := ⟨start 128 list.1, both⟩
    index := ⟨index.trans number, lt⟩
    record := entry.record
    size := entry.size
    code := entry.code
    tap := tap }

/-- The memory holds the first state of the Script rule. -/
private theorem holds_first (ret : BuiltWith hash p live old fs vm pair main alt r m
      at_.script (word sig.length) at_.cap s g o)
    (arrival : Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (checker : SignatureChecker)
    {k : Nat} (first : k = if sig = [] then 1 else 0) :
    Loop.Holds p H a (taken vm pair J)
      ⟨flags, .base, checker, (given sig pk at_.script at_.cap r k).1⟩
      ⟨vm, main, alt, pair, 2, k, (given sig pk at_.script at_.cap r k).2.1,
        (given sig pk at_.script at_.cap r k).2.2, 0, 1003⟩ 0 0 (.initial [] 0) s.mem := by
  have apart := separate ret
  obtain ⟨-, sep, -, -, c0, c1, c2, count, -, -⟩ := ret.zeros
  obtain ⟨-, -, one, two⟩ := ret.headers
  have move (o x c : Word) (n : Nat) (eq : o + x = c) :
      readLE s.mem (vm + o + x) n = readLE s.mem (vm + c) n := by rw [BitVec.add_assoc, eq]
  exact {
    owned := arrival.cells apart rfl rfl rfl rfl
    apart := Arrival.cells_apart apart rfl rfl rfl rfl
    still := arrival.still apart
    clear := Arrival.still_clear apart rfl rfl rfl rfl
    engine := h.engine_ready ret arrival wide checker first
    stack := ⟨[], rfl, (move 288 8 296 8 (by decide)).symm.trans one.2.1,
      Nat.zero_le _, trivial, by simp⟩
    altStack := ⟨[], rfl, (move 320 8 328 8 (by decide)).symm.trans two.2.1,
      Nat.zero_le _, trivial, by simp⟩
    record := ⟨c0, c1, c2⟩
    conditions := ⟨by decide, le_rfl, by decide, trivial⟩
    count := ⟨count, by decide⟩
    separator := ⟨sep, Nat.zero_le _⟩
    tap := trivial }

/-- The return address of Execute is in the stack area of the loop. -/
theorem call_slot (top : s.regs 4 = old + 208) : s.regs 4 - 8 = a.sp + word 56 := by
  rw [top, h.area.1]
  simp only [word]
  bv_omega

/-- The call of Execute changes only this stack area. -/
theorem call_off (arrival : Arrival p H a (r 14) J vm pair main alt s.mem)
    (top : s.regs 4 = old + 208) : ∀ x, a.Off x → (invoke s ra).mem x = s.mem x := by
  intro x away
  have writes : Changes [(a.sp, 64)] s.mem (puts s.mem a.sp [(56, 8, ra)]) := by
    have := puts_changes (m := s.mem) (sp := a.sp) (parts := [(0, 64)]) (l := [(56, 8, ra)]) rfl
    simpa [word] using this
  change storeLE 8 s.mem (s.regs 4 - 8) ra x = s.mem x
  rw [h.call_slot top]
  refine writes x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  exact arrival.frame.held.off_base away h.area.2

/-- After the return of NewEngine the caller calls Execute, and the script loop
can start. The loop may have more inputs than NewEngine. The theorem holds for any
further facts `extra` about them. If the engine holds a witness program, then no
signature opcode may be in the first script. -/
theorem called {extra : (Word → Prop) → Memory → Prop}
    {steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
      (∀ x, I x → J x ∧ heap x = m x) → extra J heap} {fee need spare : Nat}
    (ret : BuiltWith hash p live old fs vm pair main alt r m at_.script (word sig.length)
      at_.cap s g o) (arrival : Arrival p H a (r 14) J vm pair main alt s.mem)
    (wide : ∀ x, I x → J x) (checker : SignatureChecker) {k : Nat}
    (first : k = if sig = [] then 1 else 0)
    (deep : need + 256 ≤ a.depth)
    (rich : (given sig pk at_.script at_.cap r k).1.length * fee + spare ≤ H.room s.mem)
    (facts : extra (taken vm pair J) s.mem)
    (safe : g = none ∨ ∀ t ∈ Script.Token.readAll (given sig pk at_.script at_.cap r k).1,
      Loop.Bare t.opcode) :
    Called ⟨p, H, ⟨flags, .base, checker, (given sig pk at_.script at_.cap r k).1⟩,
      ⟨vm, main, alt, pair, 2, k, (given sig pk at_.script at_.cap r k).2.1,
        (given sig pk at_.script at_.cap r k).2.2, 0, 1003⟩, extra, steady, fee, need⟩
      (opening a r vm pair J spare) ra (invoke s ra) := by
  have lt : k < 2 := by split at first <;> omega
  have holds := h.holds_first ret arrival wide checker first
  obtain ⟨-, -, -, -, -, -, -, -, -, callback⟩ := ret.zeros
  have pointer := ret.pointer
  have fresh : Scan.Fresh s.mem (vm + 176) (given sig pk at_.script at_.cap r k).2.1
      (word (given sig pk at_.script at_.cap r k).1.length)
      (word (given sig pk at_.script at_.cap r k).2.2) := by
    have whole (v : Word) : word v.toNat = v := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have := ret.fresh
    by_cases nil : sig = []
    · have z : word sig.length = 0 := (word_nil h.short.1).mpr nil
      rw [ite_eq_left z, ite_eq_left z, ite_eq_left z] at this
      rw [ite_eq_left nil] at first
      subst first
      change Scan.Fresh s.mem (vm + 176) (r 0) (word pk.length) (word (r 1).toNat)
      rwa [whole, ← h.size]
    · have z : ¬word sig.length = 0 := fun eq => nil ((word_nil h.short.1).mp eq)
      rw [ite_eq_right z, ite_eq_right z, ite_eq_right z] at this
      rw [ite_eq_right nil] at first
      subst first
      change Scan.Fresh s.mem (vm + 176) at_.script (word sig.length) (word at_.cap.toNat)
      rwa [whole]
  obtain ⟨-, stack, -, thread, -, low, high, self, -⟩ := ret
  have move (o x c : Word) {n : Nat} (eq : o + x = c) :
      readLE s.mem (vm + o + x) n = readLE s.mem (vm + c) n := by rw [BitVec.add_assoc, eq]
  have parses : Spend.Parses (given sig pk at_.script at_.cap r k).1 := by
    unfold given
    split
    · exact h.unlocking.valid
    · exact h.locking.valid
  have ready : Loop.Ready (Job.under ⟨p, H, ⟨flags, .base, checker,
      (given sig pk at_.script at_.cap r k).1⟩, ⟨vm, main, alt, pair, 2, k,
      (given sig pk at_.script at_.cap r k).2.1, (given sig pk at_.script at_.cap r k).2.2, 0,
        1003⟩,
      extra, steady, fee, need⟩ 256) (opening a r vm pair J spare) s.mem := {
    frame := arrival.taking
    area := ⟨deep, by have := h.area.2; change 16 ≤ a.top; omega⟩
    holds := holds
    small := Nat.zero_le _
    token := ⟨⟨fresh.1, (move 176 8 184 (by decide)).symm.trans fresh.2.1,
      (move 176 16 192 (by decide)).symm.trans fresh.2.2.1,
      (move 176 28 204 (by decide)).symm.trans fresh.2.2.2.1,
      (move 176 72 248 (by decide)).symm.trans fresh.2.2.2.2.2.1⟩, Nat.zero_le _⟩
    position := ⟨(congrArg (· + 1) ((congrArg (BitVec.truncate 32)
      (move 176 32 208 (by decide)).symm).trans fresh.2.2.2.2.1)).trans
        (by decide : (-1 : BitVec 32) + 1 = BitVec.ofNat 32 0), le_rfl⟩
    nested := le_rfl
    parsed := parses
    parses := parses
    reaches := ⟨[], rfl⟩
    mode := fun t mem => ⟨rfl, safe.imp (fun none => by rw [none] at pointer; exact pointer)
      fun bare => bare t mem⟩
    extra := facts
    enough := rich }
  have slot : s.regs 4 - 8 = a.sp + word 56 := h.call_slot (stack.trans (by rw [h.top]; bv_omega))
  have still := h.call_off (ra := ra) arrival (stack.trans (by rw [h.top]; bv_omega))
  exact {
    run := ⟨rfl, slot, thread, low, high⟩
    back := by
      change readLE (storeLE 8 s.mem (s.regs 4 - 8) ra) (a.sp + word 56) 8 = ra
      rw [slot]
      exact puts_new (m := s.mem) (sp := a.sp) (off := 56) (v := ra) (l := [(56, 8, ra)]) rfl
    canonical := h.link.2
    self := self
    callback := by
      refine (Spend.TxRead.Spans.keep (P := taken vm pair J) (fun x mem => still x ?_)
        (arrival.fixed (vm + 432, 8) (by simp [fixedWords]))).trans callback
      exact arrival.taking.off x mem
    ready := ready.area_kept still }

end EngineBase

end BtcLean.Impl.ISA.X86.NewEngine
