import BtcLean.Impl.ISA.RV64.EngineCaller
import BtcLean.Impl.ISA.RV64.LoopCaller
import BtcLean.Impl.ISA.RV64.LoopEndNeeds
import BtcLean.Impl.ISA.Spend.BodyMoved

/-!
  # From NewEngine to btcd's script loop on RV64

  Checked claims:
  * The memory after NewEngine holds the transaction, the image and the two scripts as
    the loop needs them, together with the P2SH mark.
  * When the caller then calls Execute, the memory holds the first state of the
    Script rule, so the script loop can start.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {p : Permissions} {live I K : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room i count need fee spare : Nat} {m : Memory} {r : Nat → Word}
  {old ra vm pair main alt script len cap : Word} {sig pk : List UInt8}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {hash : Bool} {g : Fin 4 → Word}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

/-- The two scripts as NewEngine gets them. -/
def given (sig pk : List UInt8) (script cap : Word) (r : Nat → Word) : Scripts := fun k =>
  if k = 0 then (sig, script, cap.toNat) else (pk, r 10, (r 12).toNat)

/-- The new engine with its three arrays. -/
def spot (vm pair main alt script cap : Word) : Place :=
  ⟨vm, main, alt, pair, 2, 0, script, cap.toNat, 0, 1003⟩

/-- The start of the first script that is not empty. -/
def opening (a : StackArea) (g vm pair : Word) (I : Word → Prop) (spare : Nat) : Turn :=
  ⟨0, .initial [] 0, a, g, taken vm pair I, 0, 0, spare⟩

namespace Built

/-- The memory after the return. -/
theorem data (h : Built hash g rest p live respond old vm pair main alt r m script len cap s) :
    ∃ model, FrameData p live old vm pair m r script len cap model s.mem := by
  obtain ⟨-, -, model, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, data⟩, -⟩ := h
  exact ⟨model, data⟩

/-- The fields of the engine. -/
theorem fields (h : Built hash g rest p live respond old vm pair main alt r m script len cap s) :
    Fields m r vm pair script len cap main alt hash g s.mem := by
  obtain ⟨-, -, -, -, -, -, -, -, fields⟩ := h
  exact fields

/-- The registers after the return. -/
theorem registers
    (h : Built hash g rest p live respond old vm pair main alt r m script len cap s) :
    s.pc = r 1 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm ∧ s.regs 11 = 0 ∧
      s.regs 12 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, ⟨pc, sp, tls, self, -, tab, obj, -⟩, -⟩ := h
  exact ⟨pc, sp, tls, self, tab, obj⟩

/-- The four objects are aligned. -/
theorem lined (h : Built hash g rest p live respond old vm pair main alt r m script len cap s) :
    vm.toNat % 8 = 0 ∧ pair.toNat % 8 = 0 ∧ main.toNat % 8 = 0 ∧ alt.toNat % 8 = 0 := by
  obtain ⟨-, -, _, -, -, -, -, ⟨-, -, -, -, -, -, -, items, others, held⟩, -⟩ := h
  exact ⟨held.engine.2.2.1, held.array.2.2.1, items.2.2.1, others.2.2.1⟩

/-- The four objects do not overlap. -/
theorem separate
    (h : Built hash g rest p live respond old vm pair main alt r m script len cap s) :
    Separate vm pair main alt := by
  obtain ⟨-, -, _, -, -, -, -, ⟨-, -, -, -, -, -, -, items, others, held⟩, -⟩ := h
  have one : Span (roots live vm pair) vm 440 := held.engine.protectedSpan.mono fun _ => .inl
  have two : Span (roots live vm pair) pair 48 := held.array.protectedSpan
  have three : Span (withObject (roots live vm pair) main (24 * 1003)) main (24 * 1003) :=
    items.protectedSpan
  simp only [Separate, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    or_false, forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
  exact ⟨⟨(Apart.of_reads (held.array.apart held.engine.protectedSpan)).symm,
      (Apart.of_reads (items.apart one)).symm,
      (Apart.of_reads (others.apart (one.mono fun _ => .inl))).symm⟩,
    ⟨(Apart.of_reads (items.apart two)).symm,
      (Apart.of_reads (others.apart (two.mono fun _ => .inl))).symm⟩,
    (Apart.of_reads (others.apart three)).symm⟩

end Built

namespace EngineCaller

/-- A short script has the length zero only if it is empty. -/
theorem word_nil {l : List UInt8} (small : l.length ≤ 10000) : word l.length = 0 ↔ l = [] := by
  constructor
  · intro eq
    have := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact List.length_eq_zero_iff.mp this
  · rintro rfl
    rfl

variable (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
include h

/-- The inputs keep their values during NewEngine. -/
theorem same (ret : Built hash g rest p live respond old vm pair main alt r m at_.script
    (word sig.length) at_.cap s) (x : Word) (mem : I x) : s.mem x = m x := by
  obtain ⟨model, data⟩ := ret.data
  obtain ⟨alive, away⟩ := h.inputs x mem
  have one : ∀ j, j < 1 → x + BitVec.ofNat 64 j = x := fun j lt => by
    obtain rfl : j = 0 := by omega
    exact BitVec.add_zero x
  have read := data.kept x 1 ⟨by have := x.isLt; omega, fun j lt => (one j lt).symm ▸ alive⟩
    fun j lt => (one j lt).symm ▸ away
  have read : (s.mem x).setWidth 64 = (m x).setWidth 64 := by simpa [readLE] using read
  simpa using congrArg (BitVec.setWidth 8) read

/-- The list of the engine holds both scripts. -/
theorem listed (ret : Built hash g rest p live respond old vm pair main alt r m at_.script
    (word sig.length) at_.cap s) (arrival : Arrival p H a (r 27) K vm pair main alt s.mem)
    (k : Nat) (lt : k < 2)
    (wide : ∀ x, I x → K x := by exact fun _ mem => mem) :
    ScriptAt p (taken vm pair K) s.mem pair k (given sig pk at_.script at_.cap r k).2.1
      (given sig pk at_.script at_.cap r k).2.2 (given sig pk at_.script at_.cap r k).1 := by
  obtain ⟨model, data⟩ := ret.data
  have text {b cap : Word} {bytes : List UInt8}
      (source : ParseInput p live m old (r 27) b cap bytes)
      (span : Span I b bytes.length) : Span (Seen p (taken vm pair K)) b bytes.length ∧
        ∀ j (hj : j < bytes.length), s.mem (b + word j) = bytes[j].toBitVec :=
    ⟨⟨span.1, fun j hj => ⟨(source.access.lookup j hj).2.2.1.2 j hj, .inl (wide _ (span.2 j hj))⟩⟩,
      fun j hj => (h.same ret _ (span.2 j hj)).trans (source.contents j hj)⟩
  have record (off : Nat) (fits : off + 24 ≤ 48) :
      Span (Seen p (taken vm pair K)) (pair + word off) 24 :=
    ⟨(arrival.list.read.field off 24 fits).1, fun j hj =>
      ⟨(arrival.list.read.field off 24 fits).2 j hj, .inr (.inl (by
        have := hits_offset (a := pair) (n := 48) (i := off + j) (by omega)
        rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this))⟩⟩
  have whole (v : Word) : word v.toNat = v := by rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have cases' : k = 0 ∨ k = 1 := by omega
  rcases cases' with rfl | rfl
  · refine ⟨ret.lined.2.1, ⟨record 0 (by decide), ?_⟩, ⟨h.unlocking.fits, h.unlocking.limit, ?_⟩,
      text h.unlocking h.scripts.1⟩
    · change SliceAt s.mem (pair + word 0) at_.script (word sig.length) (word at_.cap.toNat)
      rw [whole, show pair + word 0 = pair from BitVec.add_zero pair]
      exact data.unlocking
    · change sig.length < _
      have := h.short.1
      omega
  · refine ⟨ret.lined.2.1, ⟨record 24 (by decide), ?_⟩, ⟨h.locking.fits, h.locking.limit, ?_⟩,
      text h.locking h.scripts.2⟩
    · change SliceAt s.mem (pair + 24) (r 10) (word pk.length) (word (r 12).toNat)
      rw [whole, ← h.size]
      exact data.locking
    · change pk.length < _
      have := h.short.2
      omega

/-- The memory after NewEngine holds the inputs of the loop. -/
theorem inside (ret : Built hash g rest p live respond old vm pair main alt r m at_.script
    (word sig.length) at_.cap s) (arrival : Arrival p H a (r 27) K vm pair main alt s.mem)
    (wide : ∀ x, I x → K x := by exact fun _ mem => mem) :
    LoopGiven p S V E ctx i (spot vm pair main alt at_.script at_.cap)
      (given sig pk at_.script at_.cap r) (bif hash then 1 else 0) (taken vm pair K) s.mem := by
  have fields := ret.fields
  have byte (x : Word) (seen : Seen p I x) : s.mem x = m x := h.same ret x seen.2
  have more (x : Word) (mem : I x) : taken vm pair K x ∧ s.mem x = m x :=
    ⟨.inl (wide x mem), h.same ret x mem⟩
  have C := h.checks.steady more
  have moved : Spend.TxRead.SameHeader s.mem (r 13) (vm + 8) := fun k => by
    have lt := k.isLt
    refine Eq.trans ?_ (Spend.TxRead.Spans.keep byte
      (h.spans.header.field (8 * k.val) 8 (by omega))).symm
    refine Eq.trans ?_ (fields.tx k)
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have fixed (off n : Nat) (fits : off + n ≤ 128) : Span (taken vm pair K) (vm + word off) n :=
    ⟨(arrival.engine.read.field off n (by omega)).1, fun j hj =>
      .inr (.inr ⟨(vm, 128), .head _, by
        have := hits_offset (a := vm) (n := 128) (i := off + j) (by omega)
        rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this⟩)⟩
  have more_ : ∀ x, Seen p I x → Seen p (taken vm pair K) x := fun x s => ⟨s.1, .inl (wide x s.2)⟩
  have spans := h.spans.kept byte
  have body := moved.body.trans (h.spans.body byte)
  have even : (vm + 8).toNat % 8 = 0 := by
    have : vm.toNat % 8 = 0 := ret.lined.1
    rw [BitVec.toNat_add]
    change (vm.toNat + 8) % _ % 8 = 0
    omega
  have many : Spend.TxRead.count s.mem (vm + 8 + 8) = count := by
    have one : readLE s.mem (vm + 8 + 16) 8 = readLE s.mem (r 13 + 16) 8 := moved 2
    have two : readLE s.mem (r 13 + 16) 8 = readLE m (r 13 + 16) 8 :=
      Spend.TxRead.Spans.keep byte (h.spans.header.field 16 8 (by decide))
    have fits := at_.fits
    rw [Spend.TxRead.count, show vm + 8 + 8 + 8 = vm + 8 + 16 by
      simp only [BitVec.add_assoc]; rfl, one, two, at_.size.2.2, word, BitVec.toNat_ofNat]
    omega
  exact {
    image := h.image.steady more
    checks := {
      texts := C.texts
      datas := C.datas
      barrier := C.barrier
      apart := fun j lt => by
        have flag := h.checks.barrier.1
        have := arrival.engine.apart _ (wide _ (flag.2 j lt).2)
        exact this
      cache := fields.caches.1.trans h.nocache
      index := ⟨fields.index.trans at_.index, h.body.2, many.symm ▸ at_.valid⟩
      tx := moved.spans (Legacy.spans_mono more_ spans)
        ⟨(fixed 8 64 (by decide)).1, fun j lt =>
          ⟨(arrival.engine.read.field 8 64 (by decide)).2 j lt, (fixed 8 64 (by decide)).2 j lt⟩⟩
      lined := moved.aligned (Legacy.aligned_after byte h.spans h.lined) even
      sized := moved.sized (h.sized.kept byte h.spans)
      body := h.body.1.trans body.symm
      slot := C.slot
      records := C.records
      hits := C.hits
      tables := C.tables
      scalar := C.scalar
      images := C.images
      own := ⟨fixed 72 8 (by decide), fixed 88 8 (by decide)⟩ }
    version := ⟨fixed 80 2 (by decide), fields.zeros.1⟩
    marked := ⟨fixed 82 1 (by decide), fields.mark⟩
    entry := fun k lt => h.listed ret arrival k lt wide }

/-- The engine is at the start of the first script that is not empty. -/
private theorem engine_ready
    (ret : Built hash g rest p live respond old vm pair main alt r m at_.script
      (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) K vm pair main alt s.mem)
    (wide : ∀ x, I x → K x) {L : Word → Prop} {start : Memory}
    {k : Nat} (first : k = if sig = [] then 1 else 0) :
    let j := Job.at_ (startJob p H flags ctx (spot vm pair main alt at_.script at_.cap)
      (given sig pk at_.script at_.cap r) L start fee need) (given sig pk at_.script at_.cap r) k
    Engine p (taken vm pair K) j.ctx j.pl s.mem := by
  have lt : k < 2 := by split at first <;> omega
  have entry := h.listed ret arrival k lt wide
  have F := ret.fields
  obtain ⟨-, -, lax, lax', -, -, -, -, tap, -⟩ := F.zeros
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
  obtain ⟨one, two⟩ := F.empty
  have flagged : readLE s.mem vm 4 = Spend.flagWord flags := by
    have := F.flags
    rw [show vm + 0 = vm from BitVec.add_zero vm, h.mask] at this
    exact this
  exact {
    lined := ⟨ret.lined.1, ret.lined.2.2⟩
    read := arrival.engine.read
    write := arrival.engine.write
    fixed := arrival.fixed
    flags := flagged
    wide := show 1003 ≤ 1003 ∧ 1003 + 1000 < 2 ^ 31 by decide
    main := ⟨start 288 one.1, (move 288 16 304 8 (by decide)).symm.trans one.2.2⟩
    alt := ⟨start 320 two.1, (move 320 16 336 8 (by decide)).symm.trans two.2.2⟩
    lax := ⟨lax, lax'⟩
    scripts := ⟨start 128 F.list.1.1, (move 128 8 136 8 (by decide)).symm.trans F.list.1.2.1⟩
    index := ⟨F.list.2.trans number, lt⟩
    record := entry.record
    size := entry.size
    code := entry.code
    tap := tap }

/-- The memory holds the first state of the Script rule. -/
private theorem holds_first
    (ret : Built hash g rest p live respond old vm pair main alt r m at_.script
      (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) K vm pair main alt s.mem)
    (wide : ∀ x, I x → K x) {L : Word → Prop} {start : Memory}
    {k : Nat} (first : k = if sig = [] then 1 else 0) :
    let j := Job.at_ (startJob p H flags ctx (spot vm pair main alt at_.script at_.cap)
      (given sig pk at_.script at_.cap r) L start fee need) (given sig pk at_.script at_.cap r) k
    BtcLean.Impl.ISA.Loop.Holds p H a (taken vm pair K) j.ctx j.pl 0 0 (.initial [] 0) s.mem := by
  have apart := ret.separate
  obtain ⟨-, sep, -, -, c0, c1, c2, count, -, -⟩ := ret.fields.zeros
  obtain ⟨one, two⟩ := ret.fields.empty
  have move (o x c : Word) (n : Nat) (eq : o + x = c) :
      readLE s.mem (vm + o + x) n = readLE s.mem (vm + c) n := by rw [BitVec.add_assoc, eq]
  exact {
    owned := arrival.cells apart rfl rfl rfl rfl
    apart := Arrival.cells_apart apart rfl rfl rfl rfl
    «still» := arrival.still apart
    clear := Arrival.still_clear apart rfl rfl rfl rfl
    engine := h.engine_ready ret arrival wide first
    stack := ⟨[], rfl, (move 288 8 296 8 (by decide)).symm.trans one.2.1,
      Nat.zero_le _, trivial, by simp⟩
    altStack := ⟨[], rfl, (move 320 8 328 8 (by decide)).symm.trans two.2.1,
      Nat.zero_le _, trivial, by simp⟩
    record := ⟨c0, c1, c2⟩
    conditions := ⟨by decide, le_rfl, by decide, trivial⟩
    count := ⟨count, by decide⟩
    separator := ⟨sep, Nat.zero_le _⟩
    tap := trivial }

/-- After the return of NewEngine the caller calls Execute, and the script loop
can start. If the engine holds a witness program, then the first script must have
only opcodes that do not read it. -/
theorem called (ret : Built hash g rest p live respond old vm pair main alt r m at_.script
      (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) K vm pair main alt s.mem) {k : Nat}
    (first : k = if sig = [] then 1 else 0) (deep : need + 256 ≤ a.depth)
    (rich : (given sig pk at_.script at_.cap r k).1.length * fee + spare ≤ H.room s.mem)
    (safe : g 1 = 0 ∨ ∀ t ∈ Script.Token.readAll (given sig pk at_.script at_.cap r k).1,
      Bare t.opcode)
    (wide : ∀ x, I x → K x := by exact fun _ mem => mem) :
    Called (Job.at_ (startJob p H flags ctx (spot vm pair main alt at_.script at_.cap)
        (given sig pk at_.script at_.cap r) (taken vm pair K) s.mem fee need)
          (given sig pk at_.script at_.cap r) k)
      (opening a (r 27) vm pair K spare) ra (invoke s ra) := by
  have F := ret.fields
  obtain ⟨-, sp, thread, self, -⟩ := ret.registers
  obtain ⟨-, -, -, -, -, -, -, -, -, callback⟩ := F.zeros
  have pointer : readLE s.mem (vm + 392) 8 = g 1 := F.program 1
  have fresh : Scan.Fresh s.mem (vm + 176) (given sig pk at_.script at_.cap r k).2.1
      (word (given sig pk at_.script at_.cap r k).1.length)
      (word (given sig pk at_.script at_.cap r k).2.2) := by
    have whole (v : Word) : word v.toNat = v := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have := F.fresh
    by_cases nil : sig = []
    · have z : word sig.length = 0 := (word_nil h.short.1).mpr nil
      rw [ite_eq_left z, ite_eq_left z, ite_eq_left z] at this
      rw [ite_eq_left nil] at first
      subst first
      change Scan.Fresh s.mem (vm + 176) (r 10) (word pk.length) (word (r 12).toNat)
      rwa [whole, ← h.size]
    · have z : ¬word sig.length = 0 := fun eq => nil ((word_nil h.short.1).mp eq)
      rw [ite_eq_right z, ite_eq_right z, ite_eq_right z] at this
      rw [ite_eq_right nil] at first
      subst first
      change Scan.Fresh s.mem (vm + 176) at_.script (word sig.length) (word at_.cap.toNat)
      rwa [whole]
  have move (o x c : Word) {n : Nat} (eq : o + x = c) :
      readLE s.mem (vm + o + x) n = readLE s.mem (vm + c) n := by rw [BitVec.add_assoc, eq]
  have parses : Spend.Parses (given sig pk at_.script at_.cap r k).1 := by
    unfold given
    split
    · exact h.unlocking.valid
    · exact h.locking.valid
  have regs (n : Nat) (ne : n ≠ 1) : (invoke s ra).regs n = s.regs n := by
    simp [invoke, put, ne]
  exact {
    pc := rfl
    back := by simp [invoke, put]
    stack := by
      rw [regs 2 (by decide), sp, h.top]
      change _ = a.sp + word 40
      rw [h.area.1, BitVec.add_assoc]
      rfl
    thread := (regs 27 (by decide)).trans thread
    self := (regs 10 (by decide)).trans self
    callback := callback
    ready := {
      frame := arrival.taking
      area := ⟨deep, by have := h.area.2; change 16 ≤ a.top; omega⟩
      holds := h.holds_first ret arrival wide first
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
      mode := fun t mem => ⟨rfl, safe.imp (fun none => pointer.trans none) fun bare => bare t mem⟩
      extra := fun _ mem => ⟨mem, rfl⟩
      enough := rich } }

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
