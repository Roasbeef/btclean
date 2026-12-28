import BtcLean.Impl.ISA.RV64.CoreSecp.CLibraryServed
import BtcLean.Impl.ISA.RV64.CoreSecp.Normalize

/-!
  # The signature normalizer of the spend theorems runs its linked code

  The spend theorems assume a reply for each call of
  `secp256k1_ecdsa_signature_normalize`. Here the linked code gives this reply.

  Checked claims:
  * From a legal call of the normalizer the linked code returns the reply of the library
    contract. It needs a contract for `memcpy` of the C library.
  * The objects have the representation `secpSig`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE reg)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Impl.ISA.RV64.CoreSpend (SecpService secpStack secpScratch AbiEntry)
open BtcLean.Impl.ISA.RV64.Chain (byteLibrary)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1

/-- The code and the constants that the normalizer needs. -/
def normalizeProgram : Program :=
  ⟨[ecdsaSignatureNormalizeCode, scalarNegateCode],
    ecdsaSignatureNormalize.pools ++ scalarNegate.pools⟩

/-- The linked code of the normalizer replaces the reply of the contract. -/
theorem normalize_served {p : Permissions} {lib : Library} {g : Nat → Word}
    {encode : Point → Vector UInt8 64} {s : State}
    (bytes : lib.Covers (byteLibrary p)) (fine : normalizeProgram.Permitted g p)
    (loaded : normalizeProgram.Loaded g s.mem) (at_ : s.pc = SecpService.normalize.base)
    (entry : AbiEntry p secpStack s) (needs : SecpService.normalize.needs p encode secpSig s) :
    Wide.Leads p lib s fun t => CoreSha.Back s t ∧
      SecpService.normalize.effect encode secpSig s t := by
  obtain ⟨writable, readable, clear, same, a, b, ha, hb, input⟩ := needs
  -- the operations of the two functions
  let C : Calls := fun n => if n = 53 then copyWords
    else scalarNegateSame.extract.eval fun _ _ _ => 0
  have copied : Copies32 (C 53) := copyWords_copies32
  have negated : NegatesScalar (C 15) := by
    change NegatesScalar (scalarNegateSame.extract.eval fun _ _ _ => 0)
    rw [scalarNegateSame_extract]
    exact scalarNegate_negates _
  have calls : ∀ c ∈ ecdsaSignatureNormalize.callees, ∀ q, normalizeProgram.Permitted g q →
      (∀ x, q.writable x → p.writable x) → q.readable = p.readable →
      Serves q lib (normalizeProgram.Loaded g) c (C c.number) := by
    intro c mem q permitted le rd
    change c ∈ [copy32, scalarNegateSame.toCallee] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact copy32_serves bytes le rd
    · exact Function.serves scalarNegateSame.checked
        (show scalarNegateCode ∈ normalizeProgram.texts from
          List.mem_cons_of_mem _ (List.mem_singleton_self _))
        (fun _ mem => List.mem_append_right _ mem) (fun _ mem => by cases mem) permitted
  have run := Function.serves (p := p) (lib := lib) ecdsaSignatureNormalize.checked
    (show ecdsaSignatureNormalize.code ∈ normalizeProgram.texts from List.mem_cons_self ..)
    (fun _ mem => List.mem_append_left _ mem) calls fine
  -- the memory ranges
  have r11 : reg s.regs 11 = s.regs 11 := rfl
  have r2 : reg s.regs 2 = s.regs 2 := rfl
  have r1 : reg s.regs 1 = s.regs 1 := rfl
  have small : (4224 : Nat) ≤ secpStack := by decide
  have stack : Span p.readable (s.regs 2 - 4224#64) 4224 ∧
      Span p.writable (s.regs 2 - 4224#64) 4224 :=
    ⟨top_span entry.scratch.1 small (by omega), top_span entry.scratch.2 small (by omega)⟩
  have layout : Reflect.Layout
      (ecdsaSignatureNormalize.toCallee.place (reg s.regs 1) (reg s.regs)) p
      ecdsaSignatureNormalize.toCallee.shapes := by
    have shapes : ecdsaSignatureNormalize.toCallee.shapes =
        [⟨2, 0, 4224, 16, true⟩, ⟨14, 0, 64, 1, true⟩] := rfl
    have low : Reflect.Shape.start
        (ecdsaSignatureNormalize.toCallee.place (reg s.regs 1) (reg s.regs))
        ⟨2, 0, 4224, 16, true⟩ = s.regs 2 - 4224#64 := by
      change s.regs 2 - 4224#64 + 0#64 = _
      exact BitVec.add_zero _
    have obj : Reflect.Shape.start
        (ecdsaSignatureNormalize.toCallee.place (reg s.regs 1) (reg s.regs))
        ⟨14, 0, 64, 1, true⟩ = s.regs 11 := by
      change s.regs 11 + 0#64 = _
      exact BitVec.add_zero _
    rw [shapes]
    have fit0 : Reflect.Shape.Fits
        (ecdsaSignatureNormalize.toCallee.place (reg s.regs 1) (reg s.regs)) p
        ⟨2, 0, 4224, 16, true⟩ := by
      refine ⟨low ▸ stack.1, fun _ => low ▸ stack.2, ?_⟩
      rw [low]
      have := entry.aligned
      change (s.regs 2 - 4224#64).toNat % 16 = 0
      bv_omega
    have fit1 : Reflect.Shape.Fits
        (ecdsaSignatureNormalize.toCallee.place (reg s.regs 1) (reg s.regs)) p
        ⟨14, 0, 64, 1, true⟩ :=
      ⟨obj ▸ readable, fun _ => obj ▸ writable, Nat.mod_one _⟩
    refine ⟨fun i shape at' => ?_, fun i j one two at' at'' ne writes => ?_⟩
    · match i, at' with
      | 0, h => cases h; exact fit0
      | 1, h => cases h; exact fit1
    · match i, j, at', at'', ne with
      | 0, 0, _, _, ne => exact absurd rfl ne
      | 1, 1, _, _, ne => exact absurd rfl ne
      | 0, 1, h, h', _ =>
        cases h; cases h'
        rw [low, obj]
        exact stack_apart clear small
      | 1, 0, h, h', _ =>
        cases h; cases h'
        rw [low, obj]
        exact object_apart clear small
  have equal : ecdsaSignatureNormalize.toCallee.Same (reg s.regs) := by
    refine ⟨fun e mem => ?_, fun e mem => nomatch mem⟩
    change e ∈ [(12, 11)] at mem
    rw [List.mem_singleton.mp mem]
    exact same
  refine (run s at_ entry.link loaded equal layout).mono ?_
  rintro t ⟨pc, -, done⟩
  -- the arguments and the results
  have args : ecdsaSignatureNormalize.toCallee.args (reg s.regs) s.mem =
      quad s.mem (s.regs 11) ++ quad s.mem (s.regs 11 + 32) := by
    change ((List.range 8).map fun k =>
      readLE s.mem (s.regs 11 + 0#64 + BitVec.ofNat 64 (8 * k)) 8) ++ [] ++ [] = _
    rw [List.append_nil, List.append_nil, BitVec.add_zero, eight_words]
  have outs : ecdsaSignatureNormalize.toCallee.outs (reg s.regs) t.mem (reg t.regs) =
      quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) ++ [t.regs 10] := by
    change (((List.range 8).map fun k =>
      readLE t.mem (s.regs 11 + 0#64 + BitVec.ofNat 64 (8 * k)) 8) ++ []) ++ [t.regs 10] = _
    rw [List.append_nil, BitVec.add_zero, eight_words]
  have order : groupOrder < 2 ^ 256 := by decide
  obtain ⟨first, second⟩ := (argument_secpSig (Nat.lt_trans ha order)
    (Nat.lt_trans hb order)).mp input
  have normal := ecdsaSignatureNormalize_normalizes copied negated
    (quad s.mem (s.regs 11) ++ quad s.mem (s.regs 11 + 32)) rfl (by
      change scalar (quad s.mem (s.regs 11 + 32)) < groupOrder
      rw [scalar, second]
      exact hb)
  have results (j : Nat) (x : Word)
      (h : (quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) ++ [t.regs 10])[j]? = some x) :
      x = ecdsaSignatureNormalize.extract.eval C
        (quad s.mem (s.regs 11) ++ quad s.mem (s.regs 11 + 32)) j := by
    rw [← args]
    exact done.outs j x (outs ▸ h)
  have status : t.regs 10 = ecdsaSignatureNormalize.extract.eval C
      (quad s.mem (s.regs 11) ++ quad s.mem (s.regs 11 + 32)) 8 := results 8 _ rfl
  have row : Secp.row (ecdsaSignatureNormalize.extract.eval C) 8
      (quad s.mem (s.regs 11) ++ quad s.mem (s.regs 11 + 32)) =
        quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) := by
    change (List.range 8).map _ = [readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8,
      readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8]
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [← results 0 _ rfl, ← results 1 _ rfl, ← results 2 _ rfl, ← results 3 _ rfl,
      ← results 4 _ rfl, ← results 5 _ rfl, ← results 6 _ rfl, ← results 7 _ rfl]
  obtain ⟨code, kept, high⟩ := normal
  rw [← status] at code
  rw [row] at kept high
  change quad t.mem (s.regs 11) = quad s.mem (s.regs 11) at kept
  change limbs 64 (quad t.mem (s.regs 11 + 32)) =
    Ecdsa.normalizeS (limbs 64 (quad s.mem (s.regs 11 + 32))) at high
  change t.regs 10 =
    if groupOrder / 2 < limbs 64 (quad s.mem (s.regs 11 + 32)) then 1 else 0 at code
  replace kept : limbs 64 (quad t.mem (s.regs 11)) = a := (congrArg (limbs 64) kept).trans first
  rw [second] at code high
  have below : Ecdsa.normalizeS b < groupOrder := by
    have half := Ecdsa.normalizeS_le (Nat.le_of_lt hb)
    have : groupOrder / 2 < groupOrder := by decide
    omega
  have output : ShaReply.argument t.mem (s.regs 11) 64 =
      (secpSig a (Ecdsa.normalizeS b)).toList :=
    (argument_secpSig (Nat.lt_trans ha order) (Nat.lt_trans below order)).mpr ⟨kept, high⟩
  -- the return and the memory
  have back : CoreSha.Back s t := by
    refine ⟨pc.trans r1, ?_, fun j mem => ?_⟩
    · exact done.kept 2 (by decide)
    · have all : ∀ j ∈ CoreSha.saved, j ∈ ecdsaSignatureNormalize.kept ∧ j ≠ 0 := by decide
      have := done.kept j (all j mem).1
      unfold reg at this
      rwa [ite_eq_right (all j mem).2, ite_eq_right (all j mem).2] at this
  have frame : Changes [secpScratch s, (s.regs 11, 64)] s.mem t.mem := by
    intro x away
    refine done.rest x fun shape mem _ => ?_
    have shapes : ecdsaSignatureNormalize.toCallee.shapes =
        [⟨2, 0, 4224, 16, true⟩, ⟨14, 0, 64, 1, true⟩] := rfl
    rw [shapes] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · change 4224 ≤ (x - (s.regs 2 - 4224#64 + 0#64)).toNat
      rw [BitVec.add_zero]
      exact outside_top small (away _ (List.mem_cons_self ..))
    · change 64 ≤ (x - (s.regs 11 + 0#64)).toNat
      rw [BitVec.add_zero]
      exact away (s.regs 11, 64) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  refine ⟨back, frame, Core.SecpParse.normalizeCode b, ?_, a, b, ha, hb, input, rfl, output⟩
  rw [code]
  unfold Core.SecpParse.normalizeCode
  split <;> rfl

end BtcLean.Impl.ISA.RV64.CoreSecp
