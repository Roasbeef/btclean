import BtcLean.Impl.ISA.RV64.CoreSecp.Code

/-!
  # The functions that the parsers of libsecp256k1 call

  The loaded image of a spend has the functions of libsecp256k1 that VerifyScript calls. The
  parsers among them call further functions.

  Checked claims:
  * The lists of these functions and of their constants.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.ISA.RV64.CoreSecp

/-- The functions that the parsers call, in the order of their addresses. -/
def parserCodes : List Reflect.CodeNumeral :=
  [feMulInnerCode, feSqrInnerCode, feImplNormalizeCode, feImplNormalizeVarCode,
    feImplNormalizesToZeroCode, feImplSetB32ModCode, scalarNegateCode, pubkeySaveCode,
    scalarSetB32Code, feSqrtCode, geSetXoVarCode]

/-- Their constant words, each with its address. -/
def parserWords : List (BtcLean.Impl.Btcd.RiscV.Word × BtcLean.Impl.Btcd.RiscV.Word) :=
  [(0x9b9b38, 0x1000003d10), (0x9b9b40, 0x1000003d10000), (0x9b9b48, 0xffffefffffc2e),
    (0x9b9b58, 0xbfd25e8cd0364141), (0x9b9b68, 0x5d576e7357a4501d),
    (0x9b9b70, 0xbfd25e8cd0364140), (0x9b9b78, 0xbaaedce6af48a03a), (0x9b9c20, 0x3ffffbfffff0bc),
    (0x9b9c40, 0x5d576e7357a4501c), (0x9b9c48, 0xdfe92f46681b20a0), (0x9b9c70, 0x3ffffbfffff0c3),
    (0x9b9cc0, 0xbfd25e8cd0364142), (0x9b9cc8, 0x0), (0x9b9cd0, 0xbaaedce6af48a03b),
    (0x9b9cd8, 0x0), (0x9b9ce0, 0xfffffffffffffffe), (0x9b9ce8, 0x0),
    (0x9b9cf0, 0x402da1732fc9bebf), (0x9b9d00, 0x4551231950b75fc4)]

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
