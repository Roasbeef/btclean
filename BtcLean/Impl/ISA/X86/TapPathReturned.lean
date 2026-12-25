import BtcLean.Impl.ISA.LoopKeyRule
import BtcLean.Impl.ISA.X86.EngineProgramCalled
import BtcLean.Impl.ISA.X86.EngineVerdict
import BtcLean.Impl.ISA.X86.TapPathCaller
import BtcLean.Impl.ISA.X86.TapPathOpened

/-!
  # The engine that NewEngine returns for a Taproot output on x86-64

  Checked claims:
  * NewEngine asks the fetcher for the output of the signed input, and it
    returns an engine and a nil error.
  * This engine names the program and the witness, and its fields up to the
    hash cache are inputs of Execute.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (versionOneScript witnessProgram_versionOne)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (SpendGiven taken)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script (SpendContext)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {room : Nat} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit vm pair main alt q : Word} {items : List Item}
  {wcap : Nat} {key : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {ctx : SpendContext} {s : State}

/-- The state after a return with a lookup. The table is a new object, and the entry of the
signed input holds the answer of the fetcher. -/
theorem fetched_done {script cap : Word} {g : ProgramWords}
    (h : ReturnedFetched p live respond old fs vm pair main alt r f m script cap g n row obj method
      out q s) :
    BuiltWith false p live old fs vm pair main alt r m script 0 cap s (some g) (q, n) ∧
      readLE s.mem (cell r q) 8 = out ∧ Span p.readable q (8 * n.toNat) ∧ q.toNat % 8 = 0 := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, made, -⟩, -, -, -, ok, held⟩ := h
  exact ⟨ok, held, made.1.2.1.mono fun _ user => user.2, made.2.2.1⟩

/-- NewEngine returns an engine that holds the program and the spent output. -/
theorem TapCaller.returns
    (h : TapCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit
      items wcap key at_ flags ctx) :
    ∃ vm pair main alt q s, ReturnedFetched p live respond old fs vm pair main alt r f m at_.script
      at_.cap (nativeWords r 1 key.length) n row obj method out q s := by
  obtain ⟨clean, push, minimal, on, p2sh⟩ := h.bits
  obtain ⟨both, observed, code⟩ := h.witness h.active.1
  have found := witnessProgram_versionOne h.program
  have apart (vm pair : Word) (t : State) (via : ViaPair p live respond old fs vm pair r f m t) :
      ClearAt true old vm 440 ∧ ClearAt true old pair 48 := by
    obtain ⟨u, one, -⟩ := id via
    exact ⟨h.engine vm u one, h.array vm pair t via⟩
  exact returns_fetched h.setup at_ observed clean push minimal (on.trans h.active.1)
    (p2sh.trans both) (program_ordinary found) found h.top h.zero.1 h.zero.2 h.link.1 h.objects
    apart h.free h.parser h.unlocking h.locking h.size h.stack h.allocations code h.present.1
    h.hashes h.look h.tables h.outputs h.source

/-- The entry of the signed input, with a scaled index. -/
theorem cell_eq (index : r 6 = word i) : cell r q = q + word (8 * i) := by
  rw [cell, index]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The bytes of the program follow two opcodes in the output script. -/
private theorem script_program (size : key.length = 32) (j : Nat) (lt : j < key.length) :
    ∃ h : 2 + j < (versionOneScript key).length, (versionOneScript key)[2 + j] = key[j] := by
  refine ⟨by rw [key_length size]; omega, ?_⟩
  simp [versionOneScript, Script.pushEncoding, size, Nat.add_comm 2 j]

/-- The returned engine holds the spend, and the older inputs keep their values. -/
theorem TapCaller.opened
    (h : TapCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit
      items wcap key at_ flags ctx)
    (ret : ReturnedFetched p live respond old fs vm pair main alt r f m at_.script at_.cap
      (nativeWords r 1 key.length) n row obj method out q s)
    (arrival : Loop.Arrival p H a (r 14) (withCell r q I) vm pair main alt s.mem) :
    TapOpened p ctx flags vm (r 0 + 2) (r 1 + -2) wit key items wcap
      (taken vm pair (withCell r q I)) s.mem := by
  have done := (fetched_done ret).1
  have wide : ∀ x, I x → withCell r q I x := fun _ => .inl
  have same : ∀ x, I x → taken vm pair (withCell r q I) x ∧ s.mem x = m x := h.carry done wide
  have byte : ∀ x, Seen p I x → s.mem x = m x := fun x mem => (same x mem.2).2
  have spend : SpendGiven p ctx vm (taken vm pair (withCell r q I)) s.mem :=
    h.spending done arrival wide
  have index := h.body.2
  have small : ctx.index < 2 ^ 60 := by
    have one := h.look.inside
    have two := h.look.few
    have three := at_.valid
    have four := at_.fits
    rw [at_.index, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at one
    omega
  have both := h.scripts.2
  rw [key_length h.program] at both
  have shifted (j : Nat) : r 0 + 2 + word j = r 0 + word (2 + j) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  have start : r 0 + 2 ≠ 0 := fun zero => by
    have eq := congrArg BitVec.toNat zero
    rw [BitVec.toNat_add] at eq
    change ((r 0).toNat + 2) % 2 ^ 64 = 0 at eq
    have := both.1
    omega
  refine ⟨spend, {
      tx := spend.tx
      lined := spend.lined
      index := ⟨by simpa using spend.own.field 0 8 (by decide), spend.index⟩
      slice := by
        have lt : i < Spend.TxRead.count m (r 7 + 8) := by
          have := spend.index.2
          rwa [← Spend.TxRead.body_inputs, ← h.body.1, spend.body, Spend.TxRead.body_inputs, index,
            BitVec.add_assoc]
        have list : readLE s.mem (vm + 16) 8 = readLE m (r 7 + 8) 8 := done.arguments.2.2.2 1
        have row : Spend.TxRead.entry s.mem (vm + 16) ctx.index =
            Spend.TxRead.entry m (r 7 + 8) i := by
          rw [Spend.TxRead.entry, Spend.TxRead.entry, list, index]
          exact Spend.TxRead.Spans.keep byte (h.spans.ins.field (8 * ctx.index) 8 (by omega))
        have field (off : Nat) (fits : off + 8 ≤ 24) :=
          Spend.TxRead.Spans.keep byte (((h.spans.input i lt).field 64 24 (by decide)).field off 8
            fits)
        rw [row]
        exact ⟨(field 0 (by decide)).trans h.slice.1, (field 8 (by decide)).trans h.slice.2.1,
          (field 16 (by decide)).trans h.slice.2.2⟩
      witness := h.held.kept same
      few := h.few
      small := h.few.trans_lt (by decide)
      bytes := by
        have part := both.field 2 key.length (by rw [h.program])
        refine ⟨⟨part.1, fun j lt => ⟨?_, (same _ (part.2 j lt)).1⟩⟩, fun j lt => ?_⟩
        · obtain ⟨inner, -⟩ := script_program h.program j lt
          have user := ((h.locking.access.lookup (2 + j) inner).2.2.1.2 (2 + j) inner).2
          rwa [← shifted j] at user
        · obtain ⟨inner, eq⟩ := script_program h.program j lt
          rw [shifted, ← eq]
          exact (same _ (h.scripts.2.2 (2 + j) inner)).2.trans (h.locking.contents (2 + j) inner)
      some := ⟨start, by rw [h.program]; decide⟩ }, done.words, h.program, ?_, ?_, ?_⟩
  · have fits := h.locking.fits
    rw [key_length h.program] at fits
    have : (r 1 + -2).toNat = (r 1).toNat - 2 := by
      bv_omega
    omega
  · have field := arrival.engine.read.field 0 128 (by decide)
    rw [show vm + BitVec.ofNat 64 0 = vm from BitVec.add_zero vm] at field
    exact ⟨field.1, fun j lt => .inr (.inr ⟨(vm, 128), .head _, hits_offset lt⟩)⟩
  · rw [done.arguments.1, h.mask]
    rfl

end BtcLean.Impl.ISA.X86.WitnessTap
