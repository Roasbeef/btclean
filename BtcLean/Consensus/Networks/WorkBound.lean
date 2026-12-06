import BtcLean.Consensus.HeaderChain.MaxChainWork
import BtcLean.Consensus.Networks.Testnet3
import BtcLean.Consensus.Networks.Testnet4
import BtcLean.Consensus.Networks.Signet
import BtcLean.Consensus.Networks.Regtest
/-!
  # Work bounds for the test networks

  Core's `nChainWork` is a 256-bit number, so its comparison of chains
  agrees with the comparison of their unbounded work only while the work is
  below `2 ^ 256`. `HeaderChain/WorkBound.lean` bounds the work of a valid
  mainnet chain from its length; this module does the same for testnet3,
  testnet4, signet, and regtest.

  ## Testnet3, testnet4, and signet

  These three networks retarget, so the general theorem
  `ValidHeaderChain.chainWork_le_maxChainWork` applies: each satisfies
  `RetargetBounded`, its genesis header satisfies its proof-of-work rule, and
  its no-retargeting flag is clear. The minimum-difficulty rule of testnet3
  and testnet4 and the BIP94 retarget base of testnet4 do not enter the
  bound; `HeaderChain/MaxChainWork.lean` says why. The kernel then evaluates
  `maxChainWork` for each network:

  * testnet3 and testnet4 have mainnet's limit, timespan, and genesis bits
    `0x1d00ffff`, so their bound is mainnet's: below `2 ^ 256` at 216,063
    headers and at least `2 ^ 256` at 216,064.
  * signet starts from the genesis bits `0x1e0377ae`, a larger target, so it
    takes more retargets to reach a small target: the bound is below
    `2 ^ 256` at 226,007 headers and at least `2 ^ 256` at 226,008. After 112
    retargets the smallest target is 887.

  `maxChainWork` is an upper bound on the work of a valid chain of a given
  length. These theorems prove that the bound crosses `2 ^ 256` between the
  two lengths, not that a valid chain attains it. As on mainnet, the
  retarget rule admits the smallest targets in every period when the period
  spans at most a quarter of the target timespan, and the time rule allows
  that; this is argued in prose and not proved.

  ## Regtest

  Regtest sets the no-retargeting flag, so the general theorem does not
  apply, and its bound is exact. A regtest retarget keeps the previous bits,
  a minimum-difficulty header carries the limit's encoding `0x207fffff`, and
  the minimum-difficulty walk returns the bits of an earlier header. The
  genesis bits are `0x207fffff` too, so every header of a valid regtest chain
  carries `0x207fffff` (`ValidHeaderChain.regtest_bits_eq`), whose work is 2.
  The work of a valid regtest chain is therefore exactly twice its length,
  and it is below `2 ^ 256` exactly when the chain has fewer than `2 ^ 255`
  headers. The length bound does not come from the rules that decide the
  work: the time rule alone limits a valid chain to about `11 * 2 ^ 32`
  headers, far fewer than `2 ^ 255`, but that is not used here.

  Checked claims:

  * `HeaderChainParams.testnet3_maxChainWork_216063_lt`,
    `HeaderChainParams.pow_le_testnet3_maxChainWork_216064`,
    `ValidHeaderChain.testnet3_chainWork_lt_of_length_le`: the testnet3
    bound is below `2 ^ 256` at 216,063 headers and at least `2 ^ 256` at
    216,064, and a valid testnet3 chain of at most 216,063 headers has work
    below `2 ^ 256`.
  * `HeaderChainParams.testnet4_maxChainWork_216063_lt`,
    `HeaderChainParams.pow_le_testnet4_maxChainWork_216064`,
    `ValidHeaderChain.testnet4_chainWork_lt_of_length_le`: the same for
    testnet4.
  * `HeaderChainParams.signet_maxChainWork_226007_lt`,
    `HeaderChainParams.pow_le_signet_maxChainWork_226008`,
    `HeaderChainParams.signet_minimalTarget_112`,
    `ValidHeaderChain.signet_chainWork_lt_of_length_le`: the signet bound is
    below `2 ^ 256` at 226,007 headers and at least `2 ^ 256` at 226,008, the
    smallest target after 112 retargets is 887, and a valid signet chain of
    at most 226,007 headers has work below `2 ^ 256`.
  * `ValidHeaderChain.regtest_bits_eq`, `ValidHeaderChain.regtest_chainWork_eq`,
    `ValidHeaderChain.regtest_chainWork_lt_iff`: every header of a valid
    regtest chain carries `0x207fffff`, the chain's work is twice its length,
    and the work is below `2 ^ 256` exactly when the length is below
    `2 ^ 255`.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

namespace HeaderChainParams

/-- The work bound of a testnet3 chain of 216,063 headers is below
`2 ^ 256`. -/
theorem testnet3_maxChainWork_216063_lt : testnet3.maxChainWork 216063 < 2 ^ 256 := by
  decide +kernel

/-- The work bound of a testnet3 chain of 216,064 headers is at least
`2 ^ 256`. -/
theorem pow_le_testnet3_maxChainWork_216064 : 2 ^ 256 ≤ testnet3.maxChainWork 216064 := by
  decide +kernel

/-- The work bound of a testnet4 chain of 216,063 headers is below
`2 ^ 256`. -/
theorem testnet4_maxChainWork_216063_lt : testnet4.maxChainWork 216063 < 2 ^ 256 := by
  decide +kernel

/-- The work bound of a testnet4 chain of 216,064 headers is at least
`2 ^ 256`. -/
theorem pow_le_testnet4_maxChainWork_216064 : 2 ^ 256 ≤ testnet4.maxChainWork 216064 := by
  decide +kernel

/-- The work bound of a signet chain of 226,007 headers is below
`2 ^ 256`. -/
theorem signet_maxChainWork_226007_lt : signet.maxChainWork 226007 < 2 ^ 256 := by
  decide +kernel

/-- The work bound of a signet chain of 226,008 headers is at least
`2 ^ 256`. -/
theorem pow_le_signet_maxChainWork_226008 : 2 ^ 256 ≤ signet.maxChainWork 226008 := by
  decide +kernel

/-- The smallest target of a signet header after 112 retargets is 887. -/
theorem signet_minimalTarget_112 : signet.minimalTarget 112 = 887 := by
  decide +kernel

end HeaderChainParams

namespace ValidHeaderChain

/-- A valid testnet3 header chain of at most 216,063 headers has work below
`2 ^ 256`. -/
theorem testnet3_chainWork_lt_of_length_le {headers : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.testnet3 headers) (hlen : headers.length ≤ 216063) :
    chainWork headers < 2 ^ 256 :=
  chainWork_lt_of_maxChainWork_lt PowParams.testnet3_retargetBounded.retargetArithmeticBounded
    HeaderChainParams.testnet3_genesis_proofOfWork rfl
    HeaderChainParams.testnet3_maxChainWork_216063_lt hv hlen

/-- A valid testnet4 header chain of at most 216,063 headers has work below
`2 ^ 256`. -/
theorem testnet4_chainWork_lt_of_length_le {headers : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.testnet4 headers) (hlen : headers.length ≤ 216063) :
    chainWork headers < 2 ^ 256 :=
  chainWork_lt_of_maxChainWork_lt PowParams.testnet4_retargetBounded.retargetArithmeticBounded
    HeaderChainParams.testnet4_genesis_proofOfWork rfl
    HeaderChainParams.testnet4_maxChainWork_216063_lt hv hlen

/-- A valid signet header chain of at most 226,007 headers has work below
`2 ^ 256`. -/
theorem signet_chainWork_lt_of_length_le {headers : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.signet headers) (hlen : headers.length ≤ 226007) :
    chainWork headers < 2 ^ 256 :=
  chainWork_lt_of_maxChainWork_lt PowParams.signet_retargetBounded.retargetArithmeticBounded
    HeaderChainParams.signet_genesis_proofOfWork rfl
    HeaderChainParams.signet_maxChainWork_226007_lt hv hlen

/-- Every header of a valid regtest header chain carries the bits
`0x207fffff`. -/
theorem regtest_bits_eq : {headers : List BlockHeader} →
    ValidHeaderChain HeaderChainParams.regtest headers → ∀ y ∈ headers, y.bits = 0x207fffff
  | [header], hv => by
    intro y hy
    rw [List.mem_singleton.mp hy, show header = HeaderChainParams.regtest.genesis from hv]
    rfl
  | header :: parent :: rest, hv => by
    have ih := regtest_bits_eq hv.2
    have hreq : HeaderChainParams.regtest.pow.getNextWorkRequired rest.length (parent :: rest)
        header.time = some header.bits := by
      simpa using HeaderChainParams.headerRule_requiredBits hv.1
    change PowParams.regtest.getNextWorkRequired rest.length (parent :: rest) header.time =
      some header.bits at hreq
    have htop : header.bits = 0x207fffff := by
      simp only [PowParams.getNextWorkRequired] at hreq
      split_ifs at hreq with hb hmin htime
      · rw [← Option.some.inj hreq, PowParams.regtest_powLimitCompact]
      · obtain ⟨i, y, hy, hbits, -⟩ := PowParams.regtest.minDifficultyWalk_eq_some _ _ _ hreq
        rw [← hbits]
        exact ih y (List.mem_of_getElem? hy)
      · rw [← Option.some.inj hreq]
        exact ih parent List.mem_cons_self
      · obtain ⟨first, -, hbits⟩ := Option.map_eq_some_iff.mp hreq
        rw [← hbits, PowParams.regtest_calculateNextWorkRequired]
        exact ih parent List.mem_cons_self
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact htop
    · exact ih y hy

/-- If every header of a list carries the bits `c`, the list's work is its
length times the work of `c`. -/
private theorem chainWork_of_bits_eq {c : UInt32} :
    (headers : List BlockHeader) → (∀ y ∈ headers, y.bits = c) →
      chainWork headers = headers.length * blockProof c
  | [], _ => by simp [chainWork]
  | header :: rest, h => by
    have ih := chainWork_of_bits_eq rest fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hh := h header List.mem_cons_self
    simp only [chainWork, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih, hh, Nat.succ_mul, Nat.add_comm]

/-- The work of a valid regtest header chain is exactly twice its
length. -/
theorem regtest_chainWork_eq {headers : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.regtest headers) :
    chainWork headers = 2 * headers.length := by
  have hwork : blockProof 0x207fffff = 2 := by decide +kernel
  rw [chainWork_of_bits_eq headers (regtest_bits_eq hv), hwork, Nat.mul_comm]

/-- The work of a valid regtest header chain is below `2 ^ 256` exactly when
the chain has fewer than `2 ^ 255` headers. -/
theorem regtest_chainWork_lt_iff {headers : List BlockHeader}
    (hv : ValidHeaderChain HeaderChainParams.regtest headers) :
    chainWork headers < 2 ^ 256 ↔ headers.length < 2 ^ 255 := by
  rw [regtest_chainWork_eq hv, show (2 : Nat) ^ 256 = 2 * 2 ^ 255 by norm_num]
  omega

end ValidHeaderChain

end BtcLean.Consensus
