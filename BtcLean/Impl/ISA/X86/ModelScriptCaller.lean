import BtcLean.Impl.ISA.X86.EngineScriptCaller
import BtcLean.Impl.ISA.X86.ModelStocked

/-!
  # NewEngine looks at two scripts in the example on x86-64

  NewEngine reads both scripts before it needs the witness or the hashes. Several example memories
  share the proof here. The input script can lie at any address that NewEngine can read.

  Checked claims:
  * A memory that agrees with the first one outside the record of the signed input meets the
    premises about both scripts, whatever they are.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

variable {body : TxBody} {i count : Nat} {input : TxIn} {sig pk bytes : List UInt8}
  {flags : Script.Flags} {amount a cap cache : Word} {f : Flags} {m : Memory} {sc : Word}

/-- NewEngine can still read a script of the first memory. -/
theorem Based.still (h : Based body i input sig pk m)
    (one : ScriptInput permissions live (start body i input sig pk) old thread a cap bytes)
    (low : 0x4058 ≤ a.toNat) (high : a.toNat + bytes.length ≤ 0x7d00000000d0) :
    ScriptInput permissions Relied m old thread a cap bytes :=
  { one with
    backing := one.backing.mono fun _ => .inl
    contents := fun j lt => by
      have at_ : (a + word j).toNat = a.toNat + j := by
        rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
        omega
      exact (h _ (by omega) (.inr (by omega))).trans (one.contents j lt) }

/-- NewEngine can look at any input script that it can read, and at the output script of the
example. -/
theorem Based.caller (h : Based body i input sig pk m) (l : Fits body i input sig pk)
    (at_ : Spend.Entry (UserSpan permissions.readable) m old 0x2000 (word i) i count bytes.length)
    (unlocking : ScriptInput permissions Relied m old thread at_.script at_.cap bytes) :
    ScriptCaller permissions Relied respond m (asking flags i pk amount cache sc) f old tls (pk :=
        pk)
      at_ flags := by
  have used := h.used l
  have wide {a : Word} {n : Nat} (h : Span live a n) : Span Relied a n := h.mono fun _ => .inl
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Loaded Relied old m base text
        (UserSpan permissions.executable base text.size) :=
    h.symbol (symbol_root (List.mem_append_left data mem)) (coded l mem)
  have const {base : Word} {bytes : Array (BitVec 8)} (mem : (base, bytes) ∈ data) :
      Loaded Relied old m base bytes
        (UserSpan permissions.readable base bytes.size) :=
    h.symbol (symbol_root (List.mem_append_right code mem)) (described l mem)
  exact {
    top := rfl
    zero := ⟨rfl, rfl⟩
    link := by
      change (readLE m (old + 200) 8).toNat < _
      rw [h.read (by decide) (.inr (by decide)), high_zero (by decide) (by decide) (by decide)]
      decide
    mask := flags_at (i := i) (pk := pk)
    size := rfl
    unlocking := unlocking
    locking := h.still (both_scripts l).2 (by change 0x4058 ≤ 0x9000; decide) (by
      have := l.pkSmall
      change 0x9000 + _ ≤ _
      omega)
    setup := {
      engine := image (by simp [code, engine])
      allocator := image (by simp [code, HashDriver.texts])
      engineType := const (by simp [data, constants])
      pairType := const (by simp [data, constants])
      flag := (setup_at l).flag
      protectedFlag := wide (setup_at l).protectedFlag
      separate := (setup_at l).separate
      disabled := (h.read (by decide) (.inr (by decide))).trans (setup_at l).disabled
      frame := wide (setup_at l).frame
      read := (setup_at l).read
      write := (setup_at l).write }
    parser := {
      parser := image (by simp [code, engine])
      next := image (by simp [code, OpCheckSig.texts])
      guard := wide (parser_at l).guard
      apart := (parser_at l).apart
      room := by
        change (readLE m (thread + 16) 8).toNat < _
        rw [h.guard]
        decide
      pointer := wide (parser_at l).pointer
      records := wide (parser_at l).records
      hits := wide (parser_at l).hits
      tables := h.tables l }
    scanner := ⟨image (by simp [code, engine]), fun op => Low.read (opcode_first op)⟩
    free := fun a n alive away => ⟨⟨away, relied_apart alive away (by decide) (by decide)
      (by decide), relied_apart alive away (by decide) (by decide) (by decide)⟩,
      relied_apart alive away (by decide) (by decide) (by decide)⟩
    objects := objects used fun _ => relied_busy
    engine := fun vm t via => by
      obtain ⟨rfl, -⟩ := object_place via used (by decide) (fun _ => relied_busy) (by decide)
      exact object_clear (by decide)
    array := fun vm pair t via => by
      obtain ⟨rfl, rfl, -⟩ := pair_place used via fun _ => relied_busy
      exact object_clear (by decide) }

end BtcLean.Impl.ISA.X86.Model
