import BtcLean.Impl.ISA.RV64.CoreSecp.ParseCompact
import BtcLean.Impl.ISA.RV64.CoreSecp.Served

/-!
  # The compact signature parser of the spend theorems runs its linked code

  The spend theorems assume a reply for each call of
  `secp256k1_ecdsa_signature_parse_compact`. Here the linked code gives this reply.

  Checked claims:
  * From a legal call of the parser the linked code returns the reply of the library
    contract. It needs contracts for `memcpy` and `memset` of the C library, and it needs
    that the result object can also be read.
  * The signature object has the representation `secpSig`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE reg)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Impl.ISA.RV64.CoreSpend (SecpService secpStack secpScratch AbiEntry)
open BtcLean.Impl.ISA.Core.SecpParse (compactCode compactOutput)
open BtcLean.Secp256k1

/-- The code and the constants that the parser needs. -/
def compactProgram : Program :=
  ⟨[ecdsaSignatureParseCompactCode, scalarSetB32Code],
    ecdsaSignatureParseCompact.pools ++ scalarSetB32Flag.pools⟩

/-- The linked code of the compact parser replaces the reply of the contract. -/
theorem compact_served {p : Permissions} {lib : Library} {g : Nat → Word} {copy fill : Result}
    {encode : Point → Vector UInt8 64} {s : State}
    (memcpy : ∀ q, compactProgram.Permitted g q →
      Serves q lib (compactProgram.Loaded g) copy32 copy)
    (memset : ∀ q, compactProgram.Permitted g q →
      Serves q lib (compactProgram.Loaded g) fill64 fill)
    (copies : Copies32 copy) (fills : Fills fill) (fine : compactProgram.Permitted g p)
    (loaded : compactProgram.Loaded g s.mem) (at_ : s.pc = SecpService.compact.base)
    (entry : AbiEntry p secpStack s) (needs : SecpService.compact.needs p encode secpSig s)
    (output : Span p.readable (s.regs 11) 64) :
    Wide.Leads p lib s fun t => CoreSha.Back s t ∧
      SecpService.compact.effect encode secpSig s t := by
  obtain ⟨writable, clear, readable, clear', apart⟩ := needs
  -- the operations of the functions
  let C : Calls := fun n => if n = 53 then copy else if n = 52 then fill
    else scalarSetB32Flag.extract.eval fun _ _ _ => 0
  have copied : Copies32 (C 53) := copies
  have filled : Fills (C 52) := fills
  have scalars : ReadsScalarFlag (C 116) := scalarSetB32Flag_reads _
  have calls : ∀ c ∈ ecdsaSignatureParseCompact.callees, ∀ q, compactProgram.Permitted g q →
      Serves q lib (compactProgram.Loaded g) c (C c.number) := by
    intro c mem q permitted
    change c ∈ [scalarSetB32Flag.toCallee, copy32, fill64] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact Function.serves scalarSetB32Flag.checked
        (show scalarSetB32Code ∈ compactProgram.texts from
          List.mem_cons_of_mem _ (List.mem_singleton_self _))
        (fun _ mem => List.mem_append_right _ mem) (fun _ mem => by cases mem) permitted
    · exact memcpy q permitted
    · exact memset q permitted
  have run := Function.serves (p := p) (lib := lib) ecdsaSignatureParseCompact.checked
    (show ecdsaSignatureParseCompact.code ∈ compactProgram.texts from List.mem_cons_self ..)
    (fun _ mem => List.mem_append_left _ mem) calls fine
  -- the memory ranges
  have r11 : reg s.regs 11 = s.regs 11 := rfl
  have r1 : reg s.regs 1 = s.regs 1 := rfl
  have small : (144 : Nat) ≤ secpStack := by decide
  have stack : Span p.readable (s.regs 2 - 144#64) 144 ∧ Span p.writable (s.regs 2 - 144#64) 144 :=
    ⟨top_span entry.scratch.1 small (by omega), top_span entry.scratch.2 small (by omega)⟩
  have shapes : ecdsaSignatureParseCompact.toCallee.shapes =
      [⟨2, 0, 144, 16, true⟩, ⟨14, 0, 64, 1, true⟩, ⟨15, 0, 64, 1, false⟩] := rfl
  have layout : Reflect.Layout
      (ecdsaSignatureParseCompact.toCallee.place (reg s.regs 1) (reg s.regs)) p
      ecdsaSignatureParseCompact.toCallee.shapes := by
    have low : Reflect.Shape.start
        (ecdsaSignatureParseCompact.toCallee.place (reg s.regs 1) (reg s.regs))
        ⟨2, 0, 144, 16, true⟩ = s.regs 2 - 144#64 := by
      change s.regs 2 - 144#64 + 0#64 = _
      exact BitVec.add_zero _
    have out : Reflect.Shape.start
        (ecdsaSignatureParseCompact.toCallee.place (reg s.regs 1) (reg s.regs))
        ⟨14, 0, 64, 1, true⟩ = s.regs 11 := by
      change s.regs 11 + 0#64 = _
      exact BitVec.add_zero _
    have inp : Reflect.Shape.start
        (ecdsaSignatureParseCompact.toCallee.place (reg s.regs 1) (reg s.regs))
        ⟨15, 0, 64, 1, false⟩ = s.regs 12 := by
      change s.regs 12 + 0#64 = _
      exact BitVec.add_zero _
    rw [shapes]
    have fit0 : Reflect.Shape.Fits
        (ecdsaSignatureParseCompact.toCallee.place (reg s.regs 1) (reg s.regs)) p
        ⟨2, 0, 144, 16, true⟩ := by
      refine ⟨low ▸ stack.1, fun _ => low ▸ stack.2, ?_⟩
      rw [low]
      have := entry.aligned
      change (s.regs 2 - 144#64).toNat % 16 = 0
      bv_omega
    have fit1 : Reflect.Shape.Fits
        (ecdsaSignatureParseCompact.toCallee.place (reg s.regs 1) (reg s.regs)) p
        ⟨14, 0, 64, 1, true⟩ :=
      ⟨out ▸ output, fun _ => out ▸ writable, Nat.mod_one _⟩
    have fit2 : Reflect.Shape.Fits
        (ecdsaSignatureParseCompact.toCallee.place (reg s.regs 1) (reg s.regs)) p
        ⟨15, 0, 64, 1, false⟩ :=
      ⟨inp ▸ readable, fun h => (nomatch h), Nat.mod_one _⟩
    refine ⟨fun i shape at' => ?_, fun i j one two at' at'' ne writes => ?_⟩
    · match i, at' with
      | 0, h => cases h; exact fit0
      | 1, h => cases h; exact fit1
      | 2, h => cases h; exact fit2
    · match i, j, at', at'', ne with
      | 0, 0, _, _, ne => exact absurd rfl ne
      | 1, 1, _, _, ne => exact absurd rfl ne
      | 2, 2, _, _, ne => exact absurd rfl ne
      | 0, 1, h, h', _ =>
        cases h; cases h'
        rw [low, out]
        exact stack_apart clear small
      | 0, 2, h, h', _ =>
        cases h; cases h'
        rw [low, inp]
        exact stack_apart clear' small
      | 1, 0, h, h', _ =>
        cases h; cases h'
        rw [low, out]
        exact object_apart clear small
      | 1, 2, h, h', _ =>
        cases h; cases h'
        rw [out, inp]
        exact apart
      | 2, 0, h, _, _ => cases h; cases writes
      | 2, 1, h, _, _ => cases h; cases writes
  have equal : ecdsaSignatureParseCompact.toCallee.Same (reg s.regs) := fun _ mem => by cases mem
  refine (run s at_ entry.link loaded equal layout).mono ?_
  rintro t ⟨pc, -, done⟩
  -- the arguments and the results
  have args : ecdsaSignatureParseCompact.toCallee.args (reg s.regs) s.mem =
      quad s.mem (s.regs 12) ++ quad s.mem (s.regs 12 + 32) := by
    change [] ++ ((List.range 8).map fun k =>
      readLE s.mem (s.regs 12 + 0#64 + BitVec.ofNat 64 (8 * k)) 8) ++ [] ++ [] = _
    rw [List.nil_append, List.append_nil, List.append_nil, BitVec.add_zero, eight_words]
  have outs : ecdsaSignatureParseCompact.toCallee.outs (reg s.regs) t.mem (reg t.regs) =
      quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) ++ [t.regs 10] := by
    change (((List.range 8).map fun k =>
      readLE t.mem (s.regs 11 + 0#64 + BitVec.ofNat 64 (8 * k)) 8) ++ [] ++ []) ++
        [t.regs 10] = _
    rw [List.append_nil, List.append_nil, BitVec.add_zero, eight_words]
  have parses := ecdsaSignatureParseCompact_parses scalars copied filled
    (quad s.mem (s.regs 12) ++ quad s.mem (s.regs 12 + 32)) rfl
  have results (j : Nat) (x : Word)
      (h : (quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) ++ [t.regs 10])[j]? = some x) :
      x = ecdsaSignatureParseCompact.extract.eval C
        (quad s.mem (s.regs 12) ++ quad s.mem (s.regs 12 + 32)) j := by
    rw [← args]
    exact done.outs j x (outs ▸ h)
  have status : t.regs 10 = ecdsaSignatureParseCompact.extract.eval C
      (quad s.mem (s.regs 12) ++ quad s.mem (s.regs 12 + 32)) 8 := results 8 _ rfl
  have row : Secp.row (ecdsaSignatureParseCompact.extract.eval C) 8
      (quad s.mem (s.regs 12) ++ quad s.mem (s.regs 12 + 32)) =
        quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) := by
    change (List.range 8).map _ = [readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8,
      readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8]
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [← results 0 _ rfl, ← results 1 _ rfl, ← results 2 _ rfl, ← results 3 _ rfl,
      ← results 4 _ rfl, ← results 5 _ rfl, ← results 6 _ rfl, ← results 7 _ rfl]
  rw [← status, row] at parses
  change (if bigEndian (quad s.mem (s.regs 12)) < groupOrder ∧
      bigEndian (quad s.mem (s.regs 12 + 32)) < groupOrder then
    t.regs 10 = 1 ∧ scalar (quad t.mem (s.regs 11)) = bigEndian (quad s.mem (s.regs 12)) ∧
      scalar (quad t.mem (s.regs 11 + 32)) = bigEndian (quad s.mem (s.regs 12 + 32))
    else t.regs 10 = 0 ∧ quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) =
      List.replicate 8 0) at parses
  -- the reply of the contract
  have size : (ShaReply.argument s.mem (s.regs 12) 64).length = 64 := by
    unfold ShaReply.argument
    exact List.length_ofFn ..
  have half (q : Word) : (ShaReply.argument s.mem q 32).length = 32 := by
    unfold ShaReply.argument
    exact List.length_ofFn ..
  have first : natOfBytes ((ShaReply.argument s.mem (s.regs 12) 64).take 32) =
      bigEndian (quad s.mem (s.regs 12)) := by
    rw [argument_halves, List.take_left' (half _), natOfBytes_argument]
  have second : natOfBytes ((ShaReply.argument s.mem (s.regs 12) 64).drop 32) =
      bigEndian (quad s.mem (s.regs 12 + 32)) := by
    rw [argument_halves, List.drop_left' (half _), natOfBytes_argument]
  have order : groupOrder < 2 ^ 256 := by decide
  have reply : t.regs 10 = BitVec.ofNat 64 (compactCode (ShaReply.argument s.mem (s.regs 12) 64)) ∧
      ShaReply.argument t.mem (s.regs 11) 64 =
        compactOutput secpSig (ShaReply.argument s.mem (s.regs 12) 64) := by
    unfold compactOutput compactCode
    rw [first, second]
    by_cases small : bigEndian (quad s.mem (s.regs 12)) < groupOrder ∧
        bigEndian (quad s.mem (s.regs 12 + 32)) < groupOrder
    · rw [ite_eq_left small] at parses
      obtain ⟨code, one, two⟩ := parses
      rw [ite_eq_left small, ite_eq_left rfl]
      exact ⟨code, (argument_secpSig (Nat.lt_trans small.1 order)
        (Nat.lt_trans small.2 order)).mpr ⟨one, two⟩⟩
    · rw [ite_eq_right small] at parses
      obtain ⟨code, zeroed⟩ := parses
      rw [ite_eq_right small, ite_eq_right (by decide)]
      have one : quad t.mem (s.regs 11) = [0, 0, 0, 0] := congrArg (List.take 4) zeroed
      have two : quad t.mem (s.regs 11 + 32) = [0, 0, 0, 0] := congrArg (List.drop 4) zeroed
      have none_ : (secpSig 0 0).toList = Core.SecpParse.zero := by decide +kernel
      refine ⟨code, none_ ▸ (argument_secpSig (by decide) (by decide)).mpr ⟨?_, ?_⟩⟩
      · rw [one]; rfl
      · rw [two]; rfl
  -- the return and the memory
  have back : CoreSha.Back s t := by
    refine ⟨pc.trans r1, done.kept 2 (by decide), fun j mem => ?_⟩
    have all : ∀ j ∈ CoreSha.saved, j ∈ ecdsaSignatureParseCompact.kept ∧ j ≠ 0 := by decide
    have := done.kept j (all j mem).1
    unfold reg at this
    rwa [ite_eq_right (all j mem).2, ite_eq_right (all j mem).2] at this
  have frame : Changes [secpScratch s, (s.regs 11, 64)] s.mem t.mem := by
    intro x away
    refine done.rest x fun shape mem writes => ?_
    rw [shapes] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · change 144 ≤ (x - (s.regs 2 - 144#64 + 0#64)).toNat
      rw [BitVec.add_zero]
      exact outside_top small (away _ (List.mem_cons_self ..))
    · change 64 ≤ (x - (s.regs 11 + 0#64)).toNat
      rw [BitVec.add_zero]
      exact away (s.regs 11, 64) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    · cases writes
  exact ⟨back, frame, _, reply.1, size, rfl, reply.2⟩

end BtcLean.Impl.ISA.RV64.CoreSecp
