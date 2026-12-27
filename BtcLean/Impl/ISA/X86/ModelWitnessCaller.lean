import BtcLean.Impl.ISA.X86.EngineProgramRejoin
import BtcLean.Impl.ISA.X86.ModelScriptCaller

/-!
  # The caller of NewEngine in the example memory with a witness on x86-64

  Checked claims:
  * NewEngine can look at any two scripts that fit, also if a push is incomplete.
  * The example memory with any witness meets every premise about the caller, for all flags
    and scripts that fit and have complete pushes.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend.TxRead (Spans)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Script (SpendContext)

variable {body : TxBody} {i n depth : Nat} {input : TxIn} {sig pk bytes : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {ctx : SpendContext} {amount a : Word}
  {f : Flags} {given : Given} {cache : Word} {sc : Word}

/-- No word of the arena is in use at the start. -/
theorem stocked_used (l : Fits body i input sig pk) (r : Room ledge items) :
    arena.used (stocked body i input sig pk items given) = 0 := (stocked_based r).used l

/-- The limit of the goroutine is zero. -/
theorem stocked_guard (l : Fits body i input sig pk) (r : Room ledge items) :
    readLE (stocked body i input sig pk items given) (thread + 16) 8 = 0 :=
  (stocked_based r).guard l

/-- NewEngine can look at both scripts of the example, whatever they are. -/
theorem script_caller (l : Fits body i input sig pk) (r : Room ledge items) :
    ScriptCaller permissions Relied respond (stocked body i input sig pk items given)
      (asking flags i pk amount cache sc) f old 0 (pk := pk) (stockedEntry l r) flags :=
  (stocked_based r).caller l (stockedEntry l r)
    ((stocked_based r).still (both_scripts l).1 (by change 0x4058 ≤ 0xc000; decide) (by
      have := l.sigSmall
      change 0xc000 + _ ≤ _
      omega))

/-- The memory of the example with a witness meets every premise about the caller. -/
theorem witness_caller (l : Fits ctx.tx.body i input sig pk) (r : Room ledge items)
    (index : ctx.index = i) (left : Spend.Parses sig) (right : Spend.Parses pk)
    (paired : flags.witness = true → flags.p2sh = true)
    (own : ctx.tx.inputWitness i = items) (small : depth ≤ 2 ^ 40)
    (room : n ≤ 8 * (0xf1fff800000 - 6081)) :
    EngineCaller permissions Relied (Lasting Relied old) respond heap (seat depth) n
      (stocked ctx.tx.body i input sig pk items given) (asking flags i pk amount cache sc) f old 0
      0x400000 (pk := pk) (stockedEntry l r) flags ctx sc := by
  have c := script_caller (f := f) (flags := flags) (amount := amount) (cache := cache) (sc := sc)
    (given := given) l r
  obtain ⟨spans, sized, aligned, text, -⟩ := stocked_posted (given := given) l r
  have used := stocked_used (given := given) l r
  have wide {a : Word} {n : Nat} (h : Span live a n) : Span Relied a n := h.mono fun _ => .inl
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Loaded Relied old (stocked ctx.tx.body i input sig pk items given) base text
        (UserSpan permissions.executable base text.size) :=
    stocked_symbol r (symbol_root (List.mem_append_left data mem)) (coded l mem)
  have const {base : Word} {bytes : Array (BitVec 8)} (mem : (base, bytes) ∈ data) :
      Loaded Relied old (stocked ctx.tx.body i input sig pk items given) base bytes
        (UserSpan permissions.readable base bytes.size) :=
    stocked_symbol r (symbol_root (List.mem_append_right code mem)) (described l mem)
  have script {a : Word} {n : Nat} (fits : 0x1000 ≤ a.toNat ∧ a.toNat + n ≤ 0xf9bc40) :
      Span (Lasting Relied old) a n :=
    (Low.held (.inl fits)).mono fun _ h => lasting_relied h.2
  exact {
    top := c.top
    zero := c.zero
    link := ⟨c.link, by decide⟩
    mask := c.mask
    cache := rfl
    size := c.size
    unlocking := { c.unlocking with valid := left }
    locking := { c.locking with valid := right }
    short := ⟨l.sigSmall, l.pkSmall⟩
    source :=
      have low : Low 0x2000 64 := .inl (by decide)
      ⟨low.read, wide low.live, low.apart (by decide) (by decide)⟩
    witness := fun on => by
      rw [own]
      exact ⟨paired on, stocked_length l r, image (by simp [code, engine]),
        image (by simp [code, engine]), image (by simp [code, engine]),
        image (by simp [code, engine]), image (by simp [code, engine])⟩
    setup := c.setup
    parser := c.parser
    scanner := c.scanner
    stack := ⟨image (by simp [code, Wire.lendTexts]), const (by
      simp [data, constants, GoElement.base, GoElement.image])⟩
    free := c.free
    objects := c.objects
    engine := c.engine
    array := c.array
    allocations := allocations used fun _ => relied_busy
    inputs := fun _ mem => mem
    scripts := ⟨script ⟨show 0x1000 ≤ (0xc000 : Word).toNat by decide, by
        have := l.sigSmall; change 0xc000 + _ ≤ _; omega⟩,
      script ⟨show 0x1000 ≤ (0x9000 : Word).toNat by decide, by
        have := l.pkSmall; change 0x9000 + _ ≤ _; omega⟩⟩
    spans := spans
    lined := aligned
    sized := sized
    body := ⟨text.symm, index.symm⟩
    area := ⟨rfl, (by decide : 64 ≤ 152)⟩
    later := fun vm pair main alt s _ ret => by
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, count, cached⟩ :=
        built_place used ret fun _ => relied_busy
      refine ⟨kept_arrival small count.1
        ((ret.done.data.kept _ _ ⟨guard_held.1, fun j lt => .inl (guard_held.2 j lt).1⟩
          fun j lt => (guard_held.2 j lt).2).trans (stocked_guard l r))
        (guard_held.mono fun _ => lasting_relied) fun x mine =>
          ⟨(relied_place mine).1.imp_right .inr, (relied_place mine).2⟩, ?_⟩
      rw [heap, GoHeap.guarded_room cached]
      change n ≤ 8 * (0xf1fff800000 - arena.used s.mem)
      have := count.2
      omega }

/-- There is no fetcher for spent outputs, and the caller has computed the hashes. -/
theorem witness_fetch (r : Room ledge items) :
    FetchArguments (stocked body i input sig pk items .none) (asking flags i pk amount (sc := sc))
      old := by
  refine ⟨?_, (Spend.TxRead.Spans.keep (P := fun x : Word =>
    x.toNat < 0x7e0000000000 ∧ 0x4058 ≤ x.toNat) (fun _ h =>
      WitnessFixture.outside r h.1 (.inr h.2)) (interval (by decide) fun x lo hi =>
        ⟨hi.trans_le (by decide), Nat.le_trans (by decide) lo⟩)).trans
    (high_zero (by decide) (by decide) (by decide))⟩
  change WitnessFixture.cache ledge ≠ 0
  decide

end BtcLean.Impl.ISA.X86.Model
