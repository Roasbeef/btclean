import BtcLean.Impl.ISA.RV64.CoreSecp.KeyServed
import BtcLean.Impl.ISA.RV64.CoreSecp.XOnlyParse
import BtcLean.Impl.ISA.RV64.XOnlyLibrary

/-!
  # The linked parser of x-only keys gives the reply of its contract

  Taproot reads a key with `secp256k1_xonly_pubkey_parse`. The linked code of this function
  does what the contract of the spend theorems says.

  Checked claims:
  * `xonly_served`: from a state at the entry of the parser that the contract admits, the code
    returns, changes only its result and its stack, and writes the object and the status of the
    contract.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE reg DisjointRead)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Impl.ISA.RV64.Chain (byteLibrary)
open BtcLean.Impl.ISA.RV64.CoreSpend (secpStack)
open BtcLean.Impl.ISA.Core.SecpParse (XOnlyResult xonlyCode xonlyOutput)
open BtcLean.Secp256k1

/-- The parser of x-only keys and the functions that it runs. -/
def xonlyFunctions : List Function := xonlyPubkeyParse :: keyFunctions.tail

/-- The code and the constants of these functions. -/
def xonlyProgram : Program :=
  ⟨xonlyFunctions.map (·.code), xonlyFunctions.flatMap (·.pools)⟩

/-- The linked code serves each call of the parser. -/
private theorem xonly_serves {p : Permissions} {lib : Library} {g : Nat → Word}
    (bytes : lib.Covers (byteLibrary p)) (fine : xonlyProgram.Permitted g p) :
    Serves p lib (xonlyProgram.Loaded g) xonlyPubkeyParse.toCallee
      (xonlyPubkeyParse.extract.eval (keyCalls copyWords fillWords)) := by
  have topMem : xonlyPubkeyParse ∈ xonlyFunctions := List.mem_cons_self ..
  have text (f : Function) (h : f ∈ xonlyFunctions) : f.code ∈ xonlyProgram.texts :=
    List.mem_map_of_mem h
  have pooled (f : Function) (h : f ∈ xonlyFunctions) : ∀ e ∈ f.pools, e ∈ xonlyProgram.pools :=
    fun _ mem => List.mem_flatMap.mpr ⟨f, h, mem⟩
  have rest := callees_serve (p := p) (g := g) (P := xonlyProgram)
    (fun f h => text f (List.mem_cons_of_mem _ h))
    (fun f h => pooled f (List.mem_cons_of_mem _ h)) bytes
  refine Function.serves xonlyPubkeyParse.checked (text _ topMem) (pooled _ topMem)
    (fun c h => rest c ?_) fine
  change c ∈ [fill64, feImplSetB32Mod.toCallee, geSetXoVar.toCallee, pubkeySave.toCallee] at h
  change c ∈ [fill64, feImplSetB32Mod.toCallee, geSetXoVar.toCallee, pubkeySave.toCallee,
    feSqrInner.toCallee, feMulInnerSame.toCallee, feImplNormalizesToZero.toCallee]
  exact List.mem_append_left
    [feSqrInner.toCallee, feMulInnerSame.toCallee, feImplNormalizesToZero.toCallee] h

/-- The linked code of the parser of x-only keys replaces the reply of the contract. -/
theorem xonly_served {p : Permissions} {lib : Library} {g : Nat → Word} {s : State}
    (bytes : lib.Covers (byteLibrary p)) (fine : xonlyProgram.Permitted g p)
    (loaded : xonlyProgram.Loaded g s.mem) (entry : XOnly.Entry p s .parse)
    (needs : XOnly.Service.needs p secpPoint s .parse) :
    Wide.Leads p lib s fun t => CoreSha.Back s t ∧
      Changes (XOnly.Service.parse.writes s) s.mem t.mem ∧
      XOnly.Service.parse.effect secpPoint s t := by
  obtain ⟨-, writable, output, clear, ⟨whole, wholeClear⟩, wholeApart⟩ := needs
  have at_ : s.pc = BitVec.ofNat 64 xonlyPubkeyParse.entry := entry.pc
  have r1 : reg s.regs 1 = s.regs 1 := rfl
  have small : (5152 : Nat) ≤ secpStack := by decide
  have stack : Span p.readable (s.regs 2 - 5152#64) 5152 ∧
      Span p.writable (s.regs 2 - 5152#64) 5152 :=
    ⟨top_span entry.scratch.1 small (by omega), top_span entry.scratch.2 small (by omega)⟩
  have shapes : xonlyPubkeyParse.toCallee.shapes = [⟨2, 0, 5152, 16, true⟩,
      ⟨15, 0, 32, 1, false⟩, ⟨14, 0, 64, 1, true⟩] := rfl
  let A := xonlyPubkeyParse.toCallee.place (reg s.regs 1) (reg s.regs)
  have low : Reflect.Shape.start A ⟨2, 0, 5152, 16, true⟩ = s.regs 2 - 5152#64 := by
    change s.regs 2 - 5152#64 + 0#64 = _
    exact BitVec.add_zero _
  have key : Reflect.Shape.start A ⟨15, 0, 32, 1, false⟩ = s.regs 12 := by
    change s.regs 12 + 0#64 = _
    exact BitVec.add_zero _
  have out : Reflect.Shape.start A ⟨14, 0, 64, 1, true⟩ = s.regs 11 := by
    change s.regs 11 + 0#64 = _
    exact BitVec.add_zero _
  have layout : Reflect.Layout A p xonlyPubkeyParse.toCallee.shapes := by
    rw [shapes]
    have fit0 : Reflect.Shape.Fits A p ⟨2, 0, 5152, 16, true⟩ := by
      refine ⟨low ▸ stack.1, fun _ => low ▸ stack.2, ?_⟩
      rw [low]
      have := entry.aligned
      change (s.regs 2 - 5152#64).toNat % 16 = 0
      bv_omega
    have fit1 : Reflect.Shape.Fits A p ⟨15, 0, 32, 1, false⟩ :=
      ⟨key ▸ whole, fun h => (nomatch h), Nat.mod_one _⟩
    have fit2 : Reflect.Shape.Fits A p ⟨14, 0, 64, 1, true⟩ :=
      ⟨out ▸ output, fun _ => out ▸ writable, Nat.mod_one _⟩
    refine ⟨fun i shape at' => ?_, fun i j one two at' at'' ne writes => ?_⟩
    · match i, at' with
      | 0, h => cases h; exact fit0
      | 1, h => cases h; exact fit1
      | 2, h => cases h; exact fit2
    · match i, j, at', at'', ne with
      | 0, 0, _, _, ne => exact absurd rfl ne
      | 2, 2, _, _, ne => exact absurd rfl ne
      | 1, _, h, _, _ => cases h; cases writes
      | 0, 1, h, h', _ =>
        cases h; cases h'
        rw [low, key]
        exact stack_apart wholeClear small
      | 0, 2, h, h', _ =>
        cases h; cases h'
        rw [low, out]
        exact stack_apart clear small
      | 2, 0, h, h', _ =>
        cases h; cases h'
        rw [low, out]
        exact object_apart clear small
      | 2, 1, h, h', _ =>
        cases h; cases h'
        rw [out, key]
        exact wholeApart
  have equal : xonlyPubkeyParse.toCallee.Same (reg s.regs) :=
    ⟨fun _ mem => (nomatch mem), fun _ mem => (nomatch mem)⟩
  refine (xonly_serves (lib := lib) bytes fine s at_ entry.link loaded equal layout).mono ?_
  rintro t ⟨pc, -, done⟩
  -- the arguments and the results
  have args : xonlyPubkeyParse.toCallee.args (reg s.regs) s.mem = quad s.mem (s.regs 12) := by
    change ((List.range 4).map fun k =>
      readLE s.mem (s.regs 12 + 0#64 + BitVec.ofNat 64 (8 * k)) 8) ++ ([] ++ []) ++ [] = _
    rw [List.append_nil, List.append_nil, List.append_nil, BitVec.add_zero]
    change _ = [readLE s.mem (s.regs 12) 8, readLE s.mem (s.regs 12 + 8) 8,
      readLE s.mem (s.regs 12 + 16) 8, readLE s.mem (s.regs 12 + 24) 8]
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [show s.regs 12 + BitVec.ofNat 64 (8 * 0) = s.regs 12 from BitVec.add_zero _]
    rfl
  have outs : xonlyPubkeyParse.toCallee.outs (reg s.regs) t.mem (reg t.regs) =
      quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) ++ [t.regs 10] := by
    change [] ++ (((List.range 8).map fun k =>
      readLE t.mem (s.regs 11 + 0#64 + BitVec.ofNat 64 (8 * k)) 8) ++ []) ++ [t.regs 10] = _
    rw [List.nil_append, List.append_nil, BitVec.add_zero, eight_words]
  have results (j : Nat) (x : Word)
      (h : (quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) ++ [t.regs 10])[j]? = some x) :
      x = xonlyPubkeyParse.extract.eval (keyCalls copyWords fillWords)
        (xonlyPubkeyParse.toCallee.args (reg s.regs) s.mem) j :=
    done.outs j x (outs ▸ h)
  rw [args] at results
  have facts := keyCalls_facts copyWords_copies fillWords
  have report := xonlyPubkeyParse_parses (F := keyCalls copyWords fillWords) facts.1
    fillWords_fills facts.2.1 facts.2.2.1 facts.2.2.2 (quad s.mem (s.regs 12)) rfl
  have size : (ShaReply.argument s.mem (s.regs 12) 32).length = 32 := List.length_ofFn ..
  have spec : parseXOnly (ShaReply.argument s.mem (s.regs 12) 32) =
      liftX (bigEndian (quad s.mem (s.regs 12))) := by
    rw [parseXOnly, ite_eq_left size, natOfBytes_argument]
  rw [← spec] at report
  have status := results 8 _ rfl
  have row : Secp.row (xonlyPubkeyParse.extract.eval (keyCalls copyWords fillWords)) 8
      (quad s.mem (s.regs 12)) = quad t.mem (s.regs 11) ++ quad t.mem (s.regs 11 + 32) := by
    change (List.range 8).map _ = [readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8,
      readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8, readLE t.mem _ 8]
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [← results 0 _ rfl, ← results 1 _ rfl, ← results 2 _ rfl, ← results 3 _ rfl,
      ← results 4 _ rfl, ← results 5 _ rfl, ← results 6 _ rfl, ← results 7 _ rfl]
  rw [← status, row] at report
  -- the reply of the contract
  have reply : t.regs 10 = BitVec.ofNat 64 (xonlyCode (ShaReply.argument s.mem (s.regs 12) 32)) ∧
      ShaReply.argument t.mem (s.regs 11) 64 =
        xonlyOutput secpPoint (ShaReply.argument s.mem (s.regs 12) 32) := by
    unfold xonlyCode xonlyOutput
    generalize parseXOnly (ShaReply.argument s.mem (s.regs 12) 32) = result at report ⊢
    have none_ : (secpSig 0 0).toList = Core.SecpParse.zero := by decide +kernel
    match result, report with
    | none, ⟨code, zeroed⟩ =>
      have one : quad t.mem (s.regs 11) = [0, 0, 0, 0] := congrArg (List.take 4) zeroed
      have two : quad t.mem (s.regs 11 + 32) = [0, 0, 0, 0] := congrArg (List.drop 4) zeroed
      refine ⟨code, none_ ▸ (argument_secpSig (by decide) (by decide)).mpr ⟨?_, ?_⟩⟩
      · rw [one]; rfl
      · rw [two]; rfl
    | some .infinity, ⟨_, stored⟩ => exact stored.elim
    | some (.affine x y), ⟨code, one, two⟩ =>
      change limbs 64 (quad t.mem (s.regs 11)) = x at one
      change limbs 64 (quad t.mem (s.regs 11 + 32)) = y at two
      have bound (q : Word) : limbs 64 (quad t.mem q) < 2 ^ 256 :=
        scalar_lt (n := 4) (xs := quad t.mem q) rfl
      refine ⟨code, (argument_secpSig (one ▸ bound _) (two ▸ bound _)).mpr ⟨one, two⟩⟩
  -- the return and the memory
  have back : CoreSha.Back s t := by
    refine ⟨pc.trans r1, done.kept 2 (by decide), fun j mem => ?_⟩
    have all : ∀ j ∈ CoreSha.saved, j ∈ xonlyPubkeyParse.kept ∧ j ≠ 0 := by decide
    have := done.kept j (all j mem).1
    unfold reg at this
    rwa [ite_eq_right (all j mem).2, ite_eq_right (all j mem).2] at this
  have frame : Changes (XOnly.Service.parse.writes s) s.mem t.mem := by
    intro x away
    refine done.rest x fun shape mem writes => ?_
    rw [shapes] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · change 5152 ≤ (x - (s.regs 2 - 5152#64 + 0#64)).toNat
      rw [BitVec.add_zero]
      exact outside_top small (away _ (List.mem_cons_self ..))
    · cases writes
    · change 64 ≤ (x - (s.regs 11 + 0#64)).toNat
      rw [BitVec.add_zero]
      exact away (s.regs 11, 64) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  exact ⟨back, frame, _, reply.1, rfl, reply.2⟩

end BtcLean.Impl.ISA.RV64.CoreSecp
