import BtcLean.Impl.ISA.X86.EngineRefusesScripts
import BtcLean.Impl.ISA.X86.ModelEngineNative
import BtcLean.Impl.ISA.X86.ModelMessages

/-!
  # The errors about the two scripts in the example memory on x86-64

  Checked claims:
  * The example memory has the code and the constants for every error about the two scripts.
  * The example runtime answers all requests for these errors.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (Names amdData record word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine

variable {body : TxBody} {i n : Nat} {input : TxIn} {sig pk bytes : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {f : Flags} {amount : Word} {x a sp tok : Word}
  {m : Memory} {base script cap cache : Word} {text : Array (BitVec 8)} {access : Prop}
  {given : Given} {sc : Word}

/-- What the caller relies on never changes in an error call. -/
theorem relied_fixed (h : Relied x) : Fixed x := by
  rcases h with (⟨low, free⟩ | ⟨low, -⟩ | ⟨low, -⟩) | ⟨low, top⟩ | high
  · exact ⟨.inl low, free⟩
  · refine ⟨.inr (.inr low), fun mine => ?_⟩
    have := records mine
    omega
  · refine ⟨.inr (.inr (by omega)), fun mine => ?_⟩
    have := records mine
    omega
  · refine ⟨.inr (.inl ⟨low, top⟩), fun mine => ?_⟩
    have := records mine
    omega
  · refine ⟨.inr (.inr (by omega)), fun mine => ?_⟩
    have := records mine
    omega

/-- A range below the arena. -/
theorem Low.fixed (low : Low a n) : Span Fixed a n :=
  low.held.mono fun _ h => relied_fixed (.inl h.2.1)

/-- A range in the stack or above it. -/
theorem high_fixed (low : 0x7b0000000000 ≤ a.toNat) (fits : a.toNat + n ≤ 2 ^ 64) :
    Span Fixed a n :=
  interval fits fun x lo _ => ⟨.inr (by omega), fun mine => by
    have := records mine
    omega⟩

private theorem frame_nat (low : 0x7b0000001000 ≤ sp.toNat) :
    (Next.frame sp).toNat = sp.toNat - 112 ∧ (Next.frame sp - 8).toNat = sp.toNat - 120 := by
  have := sp.isLt
  simp only [Next.frame, BitVec.toNat_sub, BitVec.reduceToNat]
  omega

private theorem add_nat {k : Nat} (small : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A range below the arena misses all writes of the tokenizer. -/
private theorem low_away (low : Low a n) (at_ : 0x7b0000001000 ≤ sp.toNat)
    (top : sp.toNat ≤ 0x7e0000000000) (rec : 0x7b0000001000 ≤ tok.toNat)
    (high : tok.toNat ≤ 0x7e0000000000) : (Next.writes sp tok).Away a n := by
  obtain ⟨one, two⟩ := frame_nat at_
  have spill : (Next.frame sp + 120).toNat = sp.toNat + 8 := by
    rw [show (120 : Word) = BitVec.ofNat 64 120 from rfl, add_nat (by omega)]
    omega
  refine ⟨low.apart (by change 0x4000000 ≤ (Next.frame sp - 8).toNat; omega)
      (by change (Next.frame sp - 8).toNat + 120 ≤ _; omega),
    low.apart (k := 8) (by change 0x4000000 ≤ (Next.frame sp + 120).toNat; omega)
      (by change (Next.frame sp + 120).toNat + 8 ≤ _; omega),
    low.apart (by change 0x4000000 ≤ tok.toNat; omega)
      (by change tok.toNat + 88 ≤ _; omega)⟩

private theorem fixed_image (mem : (base, text) ∈ code ++ data)
    (h : Loaded Relied old m base text access) (at_ : 0x7b0000001000 ≤ sp.toNat)
    (top : sp.toNat ≤ 0x7e0000000000) (rec : 0x7b0000001000 ≤ tok.toNat)
    (high : tok.toNat ≤ 0x7e0000000000) : (Next.writes sp tok).Image Fixed m base text :=
  ⟨h.1, (symbol_low mem).fixed, low_away (symbol_low mem) at_ top rec high⟩

private theorem table_low : Low btcdAMD64OpcodesBase (256 * 32) :=
  .inr (.inr (.inl (by decide)))

private theorem barrier_low : Low btcdAMD64Barrier 4 := by
  unfold Low
  decide

/-- The tokenizer can build its error at each stack address of the example. -/
private theorem layout (images : ∀ {base : Word} {text : Array (BitVec 8)}, (base, text) ∈ code →
      Loaded Relied old m base text (UserSpan permissions.executable base text.size))
    (names : Names m btcdAMD64OpcodesBase amdData) (at_ : 0x7b0000001000 ≤ sp.toNat)
    (gap : sp.toNat + 16 ≤ tok.toNat) (high : tok.toNat + 88 ≤ 0x7e0000000000) :
    Next.ErrorLayout Fixed (Next.ErrorReadable permissions) m sp tok := by
  obtain ⟨one, two⟩ := frame_nat at_
  have spill : (Next.frame sp + 120).toNat = sp.toNat + 8 := by
    rw [show (120 : Word) = BitVec.ofNat 64 120 from rfl, add_nat (by omega)]
    omega
  have inner : (Next.frame sp + 80).toNat = sp.toNat - 32 := by
    rw [show (80 : Word) = BitVec.ofNat 64 80 from rfl, add_nat (by omega)]
    omega
  have saved : (sp - 8).toNat = sp.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.reduceToNat]
    omega
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      (Next.writes sp tok).Image Fixed m base text :=
    fixed_image (List.mem_append_left data mem) (images mem) at_ (by omega) (by omega) (by omega)
  exact {
    code := image (by simp [code, OpCheckSig.texts])
    concat := image (by simp [code, others])
    box := image (by simp [code, OpCheckSig.texts])
    names := names
    table := table_low.fixed
    records := table_low.apart (by omega) (by omega)
    data := ⟨by decide, fun a lo hi => by
      have : 0x977000 ≤ a.toNat := lo
      have : a.toNat < 0xf499d0 := hi
      exact ⟨by omega, show 0x1000 ≤ a.toNat ∧ a.toNat < 2 ^ 47 by omega⟩⟩
    separate := apart (by omega) (by omega) (.inl (by omega))
    receiver := high_fixed (by omega) (by omega)
    caller := high_fixed (by omega) (by omega)
    ret := apart (by omega) (by omega) (.inr (by omega))
    link := high_fixed (by omega) (by omega)
    nested := high_fixed (by omega) (by omega)
    saved := high_fixed (by omega) (by omega)
    localArea := high_fixed (by omega) (by omega)
    access := interval (by omega) fun x lo hi =>
      ⟨by omega, show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega⟩
    barrier := barrier_low.fixed
    flag := low_away barrier_low at_ (by omega) (by omega) (by omega) }

/-- It can read the names of the opcodes and write to the stack. -/
private theorem accesses (op : UInt8) (at_ : 0x7b0000001000 ≤ sp.toNat)
    (high : sp.toNat ≤ 0x7e0000000000) : Next.ErrorAccess permissions sp op := by
  obtain ⟨one, two⟩ := frame_nat at_
  have spill : (Next.frame sp + 120).toNat = sp.toNat + 8 := by
    rw [show (120 : Word) = BitVec.ofNat 64 120 from rfl, add_nat (by omega)]
    omega
  have inner : (Next.frame sp + 80).toNat = sp.toNat - 32 := by
    rw [show (80 : Word) = BitVec.ofNat 64 80 from rfl, add_nat (by omega)]
    omega
  have small := op.toBitVec.isLt
  have base : 0x1000 ≤ btcdAMD64OpcodesBase.toNat ∧ btcdAMD64OpcodesBase.toNat < 2 ^ 32 := by
    decide
  have row : (record btcdAMD64OpcodesBase op).toNat =
      btcdAMD64OpcodesBase.toNat + op.toBitVec.toNat * 32 := by
    simp only [record, BitVec.toNat_add, BitVec.toNat_mul, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.reduceToNat]
    omega
  have field {k : Nat} (few : k ≤ 16) :
      UserSpan permissions.readable (record btcdAMD64OpcodesBase op + BitVec.ofNat 64 k) 8 := by
    have eq := add_nat (a := record btcdAMD64OpcodesBase op) (k := k) (by omega)
    exact interval (by omega) fun x lo hi =>
      ⟨by omega, show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega⟩
  exact {
    name := field (k := 8) (by decide)
    len := field (k := 16) (by decide)
    save := interval (by omega) fun x lo hi =>
      ⟨by omega, show 0x4000000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega⟩
    link := interval (by omega) fun x lo hi =>
      ⟨by omega, show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega⟩
    write := interval (by omega) fun x lo hi =>
      ⟨by omega, show 0x4000000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega⟩
    spill := interval (by omega) fun x lo hi =>
      ⟨by omega, show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega⟩ }

/-- A memory that agrees with the first one outside the record of the signed input has everything
for the errors about the two scripts. -/
theorem Based.errors (h : Based body i input sig pk m) (l : Fits body i input sig pk) :
    ScriptErrors permissions Relied Fixed respond m (asking flags i pk amount cache sc) f old tls
      script cap bytes := by
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Loaded Relied old m base text
        (UserSpan permissions.executable base text.size) :=
    h.symbol (symbol_root (List.mem_append_left data mem)) (coded l mem)
  have const {base : Word} {bytes : Array (BitVec 8)} (mem : (base, bytes) ∈ data) :
      Loaded Relied old m base bytes
        (UserSpan permissions.readable base bytes.size) :=
    h.symbol (symbol_root (List.mem_append_right code mem)) (described l mem)
  have names := ((loop_image_root l).steady (J := Relied) (heap := m) fun x low =>
    ⟨.inl (.inl ⟨by have := low.2.1; omega, low.2.2⟩), h x (by have := low.2.1; omega)
      (.inr (by have := low.1; omega))⟩).names
  have concat := image (base := btcdAMD64ConcatString4Base) (text := btcdAMD64ConcatString4)
    (by simp [code, others])
  have box := image (base := btcdAMD64ConvTBase) (text := btcdAMD64ConvT)
    (by simp [code, OpCheckSig.texts])
  have table := const (base := btcdAMD64ErrorITabBase) (bytes := btcdAMD64ErrorITab)
    (by simp [data, constants])
  have fixed {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Span Fixed base text.size := (symbol_low (List.mem_append_left data mem)).fixed
  have linked {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      (Next.writes (child old) (child old + 112)).Image Fixed
        m base text :=
    fixed_image (List.mem_append_left data mem) (image mem) (by decide) (by decide) (by decide)
      (by decide)
  exact {
    box := box
    table := table
    copies := fun _ _ _ _ => box_anywhere fun _ => relied_fixed
    parser := {
      support := {
        layout := layout image names (by decide) (by decide) (by decide)
        access := fun op => accesses op (by decide) (by decide)
        concat := concat.2.1
        box := box.2.1
        parser := linked (by simp [code, engine])
        caller := high_fixed (by decide) (by decide) }
      concat := concat.2.2.1
      box := box.2.2.1
      engine := linked (by simp [code, engine])
      caller := high_fixed (by decide) (by decide) }
    parsing := fun _ _ _ _ _ => message_runtime (fun _ h => h) _ _ _ _
    scanner := {
      support := {
        layout := layout image names (by decide) (by decide) (by decide)
        access := fun op => accesses op (by decide) (by decide)
        concat := concat.2.1
        box := box.2.1
        scanner := fixed (by simp [code, engine])
        caller := high_fixed (by decide) (by decide) }
      concat := concat.2.2
      box := box.2.2
      table := table
      protects := fun _ => relied_fixed }
    scanning := fun _ _ _ => ⟨message_runtime (fun _ h => h) _ _ _ _, fun _ _ _ =>
      box_anywhere fun _ => relied_fixed⟩ }

/-- The example with a witness has everything for these errors. -/
theorem script_errors (l : Fits body i input sig pk) (r : Room ledge items) :
    ScriptErrors permissions Relied Fixed respond (stocked body i input sig pk items given)
      (asking flags i pk amount cache sc) f old tls script cap bytes := (stocked_based r).errors l

end BtcLean.Impl.ISA.X86.Model
